From Coq Require Import String.
From Coq Require Import List.
From Coq Require Import ZArith.
Require Import Crypto.Arithmetic.PrimeFieldTheorems.
Require Import Crypto.Bedrock.Field.Interface.Representation.
Require Import Crypto.Bedrock.Field.Synthesis.New.ComputedOp.
Require Import Crypto.Bedrock.Field.Synthesis.New.WordByWordMontgomery.
Require Import Crypto.Bedrock.Field.Translation.Parameters.Defaults32.
Require Import Crypto.Bedrock.Specs.Field.
Import ListNotations.
Require Import bedrock2.WeakestPreconditionProperties.
Require Import bedrock2.WeakestPrecondition.
Require Import bedrock2.ProgramLogic.
Require Import bedrock2.Map.Separation.
Require Import bedrock2.Map.SeparationLogic.
Require Import bedrock2.Syntax.
Local Open Scope string_scope.
Local Infix "*" := sep : sep_scope.
Delimit Scope sep_scope with sep.
Local Notation function_t := ((String.string * (list String.string * list String.string * Syntax.cmd.cmd))%type).
Local Notation functions_t := (list function_t).
Local Open Scope sep_scope.

(* Parameters for p224 field. *)
Section Field.
  Definition n : nat := 4.
  Definition m : Z := (2^224 - 2^96 + 1)%Z.

  Existing Instances Bitwidth32.BW32
    Defaults32.default_parameters Defaults32.default_parameters_ok.
  Definition prefix : string := "p224_"%string.

  (* Define p224 field *)
  Instance field_parameters : FieldParameters.
  Proof using Type.
    let M := (eval vm_compute in m) in
    (* curve 'A' parameter *)
    let a := constr:(Zmod.of_Z M (m - 3)) in
    let prefix := constr:("p224_felem_"%string) in
    eapply
      (field_parameters_prefixed
         M ((a - Zmod.of_Z _ 2) / Zmod.of_Z _ 4)%Zmod prefix).
  Defined.

  Definition to_mont_string := prefix ++ "to_mont".
  Definition from_mont_string := prefix ++ "from_mont".

  Require Import bedrock2.BasicC32Semantics.

  (* Call fiat-crypto pipeline on all field operations *)
  Instance p224_ops : @word_by_word_Montgomery_ops from_mont_string to_mont_string _ _ _ _ _ _ _ _ _ (WordByWordMontgomery.n m machine_wordsize) m.
  Proof using Type. Time constructor; make_computed_op. Defined.

  Instance frep224 : FieldRepresentation := field_representation m.
  Instance frep224_raw : FieldRepresentation := field_representation_raw m.
  Instance frep224_ok : FieldRepresentation_ok (field_representation:=frep224).
  Proof.
    apply Crypto.Bedrock.Field.Synthesis.New.Signature.field_representation_ok.
    intros. assumption.
    let c := eval lazy in felem_size_in_bytes in change felem_size_in_bytes with c.
    Lia.lia.
  Defined.
  Instance frep224_raw_ok : FieldRepresentation_ok (field_representation:=frep224_raw).
  Proof.
    apply Crypto.Bedrock.Field.Synthesis.New.Signature.field_representation_ok.
    intros. assumption.
    let c := eval lazy in felem_size_in_bytes in change felem_size_in_bytes with c.
    Lia.lia.
  Defined.


  (**** Translate each field operation into bedrock2 and apply bedrock2 backend
        field pipeline proofs to prove the bedrock2 functions are correct. ****)

        Local Ltac begin_derive_bedrock2_func :=
        lazymatch goal with
        | |- context [spec_of_BinOp bin_mul] => eapply mul_func_correct
        | |- context [spec_of_UnOp un_square] => eapply square_func_correct
        | |- context [spec_of_BinOp bin_add] => eapply add_func_correct
        | |- context [spec_of_BinOp bin_sub] => eapply sub_func_correct
        | |- context [spec_of_UnOp un_opp] => eapply opp_func_correct
        (* | |- context [spec_of_UnOp un_scmula24] => eapply scmula24_func_correct *)
        | |- context [spec_of_from_bytes] => eapply from_bytes_func_correct
        | |- context [spec_of_to_bytes] => eapply to_bytes_func_correct
        end.

        Ltac epair :=
          lazymatch goal with
          | f := _ : string * Syntax.func |- _ =>
            let p := open_constr:((_, _)) in
            unify f p;
            subst f
          end.

        Ltac derive_bedrock2_func op :=
        epair;
        begin_derive_bedrock2_func;
        (* this goal fills in the evar, so do it first for [abstract] to be happy *)
        try lazymatch goal with
            | |- _ = b2_func _ => vm_compute; reflexivity
            end;
        (* solve all the remaining goals *)
        lazymatch goal with
        | |- _ = @ErrorT.Success ?ErrT unit tt =>
          abstract (vm_cast_no_check (@eq_refl _ (@ErrorT.Success ErrT unit tt)))
        | |- Func.valid_func _ =>
          eapply Func.valid_func_bool_iff;
          abstract vm_cast_no_check (eq_refl true)
        | |- (_ = _)%Z => vm_compute; reflexivity
        | |- (felem_size_in_bytes <= 2 ^ _)%Z => vm_compute; discriminate
        end.

  Local Notation functions_contain functions f :=
    (Interface.map.get functions (fst f) = Some (snd f)).

  Derive p224_from_bytes
         SuchThat (forall functions,
                      functions_contain functions p224_from_bytes ->
                      spec_of_from_bytes
                        (field_representation:=frep224_raw)
                        functions)
         As p224_from_bytes_correct.
  Proof. Time derive_bedrock2_func from_bytes_op. Qed.

  Derive p224_to_bytes
         SuchThat (forall functions,
                      functions_contain functions p224_to_bytes ->
                      spec_of_to_bytes
                        (field_representation:=frep224_raw)
                        functions)
         As p224_to_bytes_correct.
  Proof. Time derive_bedrock2_func to_bytes_op. Qed.

  Derive p224_mul
         SuchThat (forall functions,
                      functions_contain functions p224_mul ->
                      spec_of_BinOp bin_mul
                        (field_representation:=frep224)
                        functions)
         As p224_mul_correct.
  Proof. Time derive_bedrock2_func mul_op. Qed.

  Derive p224_square
         SuchThat (forall functions,
                      functions_contain functions p224_square ->
                      spec_of_UnOp un_square
                        (field_representation:=frep224)
                        functions)
         As p224_square_correct.
  Proof. Time derive_bedrock2_func square_op. Qed.

  Derive p224_add
         SuchThat (forall functions,
                      functions_contain functions p224_add ->
                      spec_of_BinOp bin_add
                        (field_representation:=frep224)
                        functions)
         As p224_add_correct.
  Proof. Time derive_bedrock2_func add_op. Qed.

  Derive p224_sub
         SuchThat (forall functions,
                      functions_contain functions p224_sub ->
                      spec_of_BinOp bin_sub
                        (field_representation:=frep224)
                        functions)
         As p224_sub_correct.
  Proof. Time derive_bedrock2_func sub_op. Qed.

  (*TODO: adapt derive_bedrock2_func to also derive the remaining functions.*)
  Derive p224_from_mont
         SuchThat (forall functions,
                      functions_contain functions p224_from_mont ->
                      spec_of_UnOp un_from_mont
                        (field_representation:=frep224)
                        functions)
         As p224_from_mont_correct.
  Proof.
    epair.
    eapply (from_mont_func_correct _ _ _ from_mont_string to_mont_string).
        - vm_compute; reflexivity.
        - vm_compute; discriminate.
        - eapply Func.valid_func_bool_iff. abstract vm_cast_no_check (eq_refl true).
          Unshelve.
            + auto.
            + auto.
  Qed.

  Derive p224_to_mont
         SuchThat (forall functions,
                      functions_contain functions p224_to_mont ->
                      spec_of_UnOp un_to_mont
                        (field_representation:=frep224)
                        functions)
         As to_from_mont_correct.
  Proof.
    epair.
    eapply (to_mont_func_correct _ _ _ from_mont_string to_mont_string).
        - vm_compute; reflexivity.
        - vm_compute; discriminate.
        - eapply Func.valid_func_bool_iff. abstract vm_cast_no_check (eq_refl true).
          Unshelve. all: auto.
     Qed.

  Derive p224_select_znz
           SuchThat (forall functions,
                      functions_contain functions p224_select_znz ->
                      spec_of_selectznz
                        (field_representation:=frep224)
                        functions)
         As select_znz_correct.
  Proof.
    epair.
    eapply select_znz_func_correct. 1,2:auto.
        - vm_compute; reflexivity.
        - vm_compute; discriminate.
        - eapply Func.valid_func_bool_iff. abstract vm_cast_no_check (eq_refl true).
     Qed.
End Field.

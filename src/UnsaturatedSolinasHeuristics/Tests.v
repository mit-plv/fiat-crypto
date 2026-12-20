From Coq Require Import String.
From Coq Require Import List.
From Coq Require Import ZArith.
From Coq Require Import Lia.
Require Import Crypto.Arithmetic.Core.
Require Import Crypto.Arithmetic.ModOps.
Require Import Crypto.Arithmetic.Partition.
Require Import Crypto.Util.Option.
Require Import Crypto.UnsaturatedSolinasHeuristics.
Require Import Crypto.Util.Strings.Show.
Require Import Crypto.Util.Strings.ParseArithmeticToTaps.
Require Import Crypto.Util.OptionList.
Import ListNotations.
Import Coq.Lists.List.
Local Open Scope option_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Open Scope core_scope.

Definition single_tap_primes : list string :=
  [
    (* single-tap: *)

    "2^127 - 1"; (* "kummer strikes back" *)
  "2^129 - 25";
  "2^130 - 5"; (* poly1305 *)
  "2^137 - 13";
  "2^140 - 27";
  "2^141 - 9";
  "2^150 - 5";
  "2^150 - 3";
  "2^152 - 17";
  "2^158 - 15";
  "2^165 - 25";
  "2^166 - 5";
  "2^171 - 19";
  "2^174 - 17";
  "2^174 - 3";
  "2^189 - 25";
  "2^190 - 11";
  "2^191 - 19";
  "2^194 - 33";
  "2^196 - 15";
  "2^198 - 17";
  "2^206 - 5";
  "2^212 - 29";
  "2^213 - 3";
  "2^221 - 3";
  "2^222 - 117";
  "2^226 - 5";
  "2^230 - 27";
  "2^235 - 15";
  "2^243 - 9";
  "2^251 - 9";
  "2^255 - 765";
  "2^255 - 19"; (* curve25519 *)
  "2^256 - 189";
  "2^266 - 3";
  "2^285 - 9";
  "2^291 - 19";
  "2^321 - 9";
  "2^336 - 17";
  "2^336 - 3";
  "2^338 - 15";
  "2^369 - 25";
  "2^379 - 19";
  "2^382 - 105";
  "2^383 - 421";
  "2^383 - 187";
  "2^383 - 31";
  "2^384 - 317";
  "2^389 - 21";
  "2^401 - 31";
  "2^413 - 21";
  "2^414 - 17";
  "2^444 - 17";
  "2^452 - 3";
  "2^468 - 17";
  "2^488 - 17";
  "2^489 - 21";
  "2^495 - 31";
  "2^511 - 481";
  "2^511 - 187";
  "2^512 - 569";
  "2^521 - 1" (* p521 *)
  ].

Definition two_tap_golden_ratio_primes : list string :=
  [

    (* two taps, golden ratio: *)

    "2^192 - 2^64 - 1";
  "2^216 - 2^108 - 1";
  "2^322 - 2^161 - 1";
  "2^416 - 2^208 - 1";
  "2^448 - 2^224 - 1"; (* goldilocks *)
  "2^450 - 2^225 - 1";
  "2^480 - 2^240 - 1" (* ridinghood *)
  ].

Definition two_or_more_tap_primes : list string :=
  [
    (* two or more taps *)

    "2^205 - 45*2^198 - 1";
  "2^224 - 2^96 + 1"; (* p224 *)
  "2^256 - 2^224 + 2^192 + 2^96 - 1"; (* p256 *)
  "2^256 - 2^32 - 977"; (* bitcoin *)
  "2^256 - 4294968273"; (* bitcoin, for 64-bit impl *)
  "2^384 - 2^128 - 2^96 + 2^32 - 1" (* p384 *)
  ].

Definition montgomery_friendly_primes : list string :=
  [
    (* Montgomery-Friendly *)

    "2^256 - 88*2^240 - 1";
  "2^254 - 127*2^240 - 1";
  "2^384 - 79*2^376 - 1";
  "2^384 - 5*2^368 - 1";
  "2^512 - 491*2^496 - 1";
  "2^510 - 290*2^496 - 1"
  ].

Definition multitap_primes : list string :=
  two_tap_golden_ratio_primes
    ++ two_or_more_tap_primes
    ++ montgomery_friendly_primes.

Definition primes : list string :=
  single_tap_primes ++ multitap_primes.

Local Instance : tight_upperbound_fraction_opt := default_tight_upperbound_fraction.

(** [Z.modulo] and [Z.div] perform a quadratic long division, but the divisors
    here are almost always powers of two. Stripping their factors of two first
    makes these divisions linear. *)
Fixpoint fast_modulo_pos (a : Z) (b : positive) : Z
  := match b with
     | xH => 0
     | xO b => let r := fast_modulo_pos (Z.div2 a) b in
               if Z.odd a then Z.succ_double r else Z.double r
     | xI _ => a mod Zpos b
     end.
Fixpoint fast_div_pos (a : Z) (b : positive) : Z
  := match b with
     | xH => a
     | xO b => fast_div_pos (Z.div2 a) b
     | xI _ => a / Zpos b
     end.
Definition fast_modulo (a b : Z) : Z
  := match b with Zpos b => fast_modulo_pos a b | _ => a mod b end.
Definition fast_div (a b : Z) : Z
  := match b with Zpos b => fast_div_pos a b | _ => a / b end.

Lemma fast_div_pos_correct b : forall a, fast_div_pos a b = a / Zpos b.
Proof.
  induction b as [b IH|b IH|]; intro a; cbn [fast_div_pos]; [ reflexivity | | now rewrite Z.div_1_r ].
  rewrite IH, Z.div2_div, Z.div_div by lia; reflexivity.
Qed.

Lemma fast_modulo_pos_correct b : forall a, fast_modulo_pos a b = a mod Zpos b.
Proof.
  induction b as [b IH|b IH|]; intro a; cbn [fast_modulo_pos]; [ reflexivity | | now rewrite Z.mod_1_r ].
  rewrite IH, (Pos2Z.inj_xO b), Z.rem_mul_r, <- Z.div2_div, Zmod_odd by lia.
  destruct (Z.odd a); [ rewrite Z.succ_double_spec | rewrite Z.double_spec ]; lia.
Qed.

Lemma fast_modulo_correct a b : fast_modulo a b = a mod b.
Proof. destruct b; [ reflexivity | apply fast_modulo_pos_correct | reflexivity ]. Qed.

Lemma fast_div_correct a b : fast_div a b = a / b.
Proof. destruct b; [ reflexivity | apply fast_div_pos_correct | reflexivity ]. Qed.

Local Ltac abstract_division t :=
  let t := (eval cbv beta delta [
                   get_possible_limbs overflow_free loose_upperbounds balance tight_upperbounds
                   prime_upperbound_list distribute_balance distribute_balance_step
                   Partition.partition ModOps.weight
                   Positional.squaremod Positional.encode Positional.scmul Positional.mulmod Positional.add
                   Positional.chained_carries Positional.carry_reduce Positional.carry
                   Positional.from_associational Positional.to_associational Positional.place Positional.zeros
                   Associational.repeat_reduce Associational.reduce_square Associational.split_one
                   Associational.reduce Associational.split Associational.carry Associational.carryterm
                   Associational.mul Associational.square
                 ] in t) in
  match eval pattern Z.modulo, Z.div in t with ?f _ _ => exact f end.

Definition gen_get_possible_limbs
  := ltac:(abstract_division (@get_possible_limbs default_tight_upperbound_fraction)).
Definition gen_balance
  := ltac:(abstract_division (@balance default_tight_upperbound_fraction)).

Definition fast_get_possible_limbs := gen_get_possible_limbs fast_modulo fast_div.
Definition fast_balance := gen_balance fast_modulo fast_div.

(** The divisions occur under binders, so replacing them by rewriting would
    require functional extensionality. We avoid this axiom by using explicit
    congruence lemmas instead. *)
Lemma map_cong {A B} (f g : A -> B) l l'
  : (forall x, f x = g x) -> l = l' -> List.map f l = List.map g l'.
Proof. intros H ->; now apply List.map_ext. Qed.

Lemma flat_map_cong {A B} (f g : A -> list B) l l'
  : (forall x, f x = g x) -> l = l' -> List.flat_map f l = List.flat_map g l'.
Proof. intros H ->; now apply List.flat_map_ext. Qed.

Lemma filter_cong {A} (f g : A -> bool) l
  : (forall x, f x = g x) -> List.filter f l = List.filter g l.
Proof. intros; now apply List.filter_ext. Qed.

Lemma partition_cong {A} (f g : A -> bool) l l'
  : (forall x, f x = g x) -> l = l' -> List.partition f l = List.partition g l'.
Proof. intros H ->; induction l' as [|x l' IH]; cbn; rewrite ?IH, ?H; reflexivity. Qed.

Lemma fold_right_cong {A B} (f g : B -> A -> A) a a' l l'
  : (forall x y, f x y = g x y) -> a = a' -> l = l'
    -> List.fold_right f a l = List.fold_right g a' l'.
Proof. intros H -> ->; induction l' as [|x l' IH]; cbn; rewrite ?IH, ?H; reflexivity. Qed.

Lemma list_rect_cong {A B} (a a' : B) (f g : A -> list A -> B -> B) l l'
  : a = a' -> (forall x xs r, f x xs r = g x xs r) -> l = l'
    -> list_rect (fun _ => B) a f l = list_rect (fun _ => B) a' g l'.
Proof. intros -> H ->; induction l' as [|x l' IH]; cbn; rewrite ?IH, ?H; reflexivity. Qed.

Lemma nat_rect_arrow_cong {A B} (f f' : A -> B) (g g' : nat -> (A -> B) -> A -> B) n x x'
  : (forall x, f x = f' x)
    -> (forall n r r', (forall x, r x = r' x) -> forall x, g n r x = g' n r' x)
    -> x = x'
    -> nat_rect (fun _ => A -> B) f g n x = nat_rect (fun _ => A -> B) f' g' n x'.
Proof.
  intros Hf Hg ->; revert x'; induction n as [|n IH]; cbn; intros; [ apply Hf | now apply Hg ].
Qed.

Lemma app_cong {A B} (f g : A -> B) x y : f = g -> x = y -> f x = g y.
Proof. now intros -> ->. Qed.

Lemma let_cong {A B} (f g : A -> B) x y : x = y -> (forall z, f z = g z) -> f x = g y.
Proof. intros ->; auto. Qed.

Local Ltac cong :=
  intros; cbv beta;
  lazymatch goal with
  | |- ?x = ?x => exact eq_refl
  | |- fast_modulo _ _ = _ => refine (eq_trans (fast_modulo_correct _ _) _); apply f_equal2; cong
  | |- fast_div _ _ = _ => refine (eq_trans (fast_div_correct _ _) _); apply f_equal2; cong
  | |- List.map _ _ = _ => apply map_cong; cong
  | |- List.flat_map _ _ = _ => apply flat_map_cong; cong
  | |- List.filter _ _ = _ => apply filter_cong; cong
  | |- List.partition _ _ = _ => apply partition_cong; cong
  | |- List.fold_right _ _ _ = _ => apply fold_right_cong; cong
  | |- list_rect _ _ _ _ = _ => apply list_rect_cong; cong
  | |- nat_rect _ _ _ _ _ = _ => apply nat_rect_arrow_cong; cong
  | |- (let x := ?a in @?f x) = (let y := ?b in @?g y)
    => lazymatch type of a with
       | _ -> _ => change (f a = g b); cong
       | _ => apply (let_cong f g a b); cong
       end
  | |- (let x := ?a in @?f x) ?u ?u' = (let y := ?b in @?g y) ?v ?v'
    => apply (let_cong (fun x => f x u u') (fun y => g y v v') a b); cong
  | |- (let x := ?a in @?f x) ?u ?u' ?u'' = (let y := ?b in @?g y) ?v ?v' ?v''
    => apply (let_cong (fun x => f x u u' u'') (fun y => g y v v' v'') a b); cong
  | |- LetIn.Let_In ?a ?f = LetIn.Let_In ?b ?g => apply (let_cong f g a b); cong
  | |- match ?b with _ => _ end = match ?b' with _ => _ end
    => let H := fresh in assert (H : b = b') by cong; try rewrite H; clear H; destruct b'; cong
  | H : forall x, ?f x = ?g x |- ?f _ = ?g _ => apply H
  | |- ?f ?x = ?g ?y => apply (app_cong f g x y); cong
  end.

Lemma fast_balance_correct n s c
  : fast_balance n s c = @balance default_tight_upperbound_fraction n s c.
Proof.
  change (gen_balance fast_modulo fast_div n s c = gen_balance Z.modulo Z.div n s c).
  cbv beta delta [gen_balance]; cong.
Qed.

Lemma fast_get_possible_limbs_correct s c w
  : fast_get_possible_limbs s c w = @get_possible_limbs default_tight_upperbound_fraction s c w.
Proof.
  change (gen_get_possible_limbs fast_modulo fast_div s c w = gen_get_possible_limbs Z.modulo Z.div s c w).
  cbv beta delta [gen_get_possible_limbs]; cong.
Qed.

(* 15.5 s for primes up to 2^301 *)
(* 25.674 s for primes up to 2^351 *)
(* 76.298 s for primes 2^300 up to 2^401 *)
Local Open Scope nat_scope.
Local Open Scope core_scope.
Local Set NativeCompute Profiling.
Local Set NativeCompute Timing.
Time Definition possible_limbs :=
  Eval native_compute in
    Option.List.lift
      (Option.List.map
         (fun p => match parseZ_arith_to_taps p with
                   | Some (s, c)
                     => if (s <=? 2^350)%Z
                        then Some (Some (p, [(64, fast_get_possible_limbs s c 64); (32, fast_get_possible_limbs s c 32)]))
                        else None
                   | None => Some None
                   end)
         primes).

Import ListUtil.
Time Definition balances
  := Eval native_compute in
      option_map
       (fun ps
        => Option.List.lift
             (List.map
                (fun '(p, ls)
                 => option_map
                      (fun '(s, c)
                       => (p,
                           List.map
                             (fun '(bw, ns)
                              => List.map
                                   (fun n
                                    => let bal := fast_balance n s c in
                                       let tub := @tight_upperbounds default_tight_upperbound_fraction n s c in
                                       let dif := List.map2 Z.sub bal tub in
                                       ((bw, n),
                                        ("balance:                                        ",
                                         (let show_lvl_Z := PowersOfTwo.show_lvl_Z in show bal),
                                         (let show_lvl_Z := Hex.show_lvl_Z in show bal)),
                                        ("tight_upperbounds:                              ",
                                         (let show_lvl_Z := PowersOfTwo.show_lvl_Z in show tub),
                                         (let show_lvl_Z := Hex.show_lvl_Z in show tub)),
                                        ("balance - tight_upperbounds:                    ",
                                         (let show_lvl_Z := PowersOfTwo.show_lvl_Z in show dif),
                                         (let show_lvl_Z := Hex.show_lvl_Z in show dif))))
                                   ns)
                             ls))
                      (parseZ_arith_to_taps p))
                ps))
       possible_limbs.
Local Notation "[ ]" := nil (format "[ ]") : core_scope.
Local Notation "[ x ]" := (cons x nil) : core_scope.
Local Notation "[ x ; y ; .. ; z ]" :=  (cons x (cons y .. (cons z nil) ..)) (format "'[hv ' [ x ;  '/' y ;  '/' .. ;  '/' z ] ']'") : core_scope.
Local Close Scope list_scope.
Local Open Scope core_scope.
Set Printing Width 250.
Redirect "Crypto.UnsaturatedSolinasHeuristics.Tests.get_possible_limbs"
         Print possible_limbs.
Redirect "Crypto.UnsaturatedSolinasHeuristics.Tests.get_balances"
         Print balances.

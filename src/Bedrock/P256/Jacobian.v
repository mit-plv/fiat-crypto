From Coq Require Import Zmod.
Require Import coqutil.Datatypes.List.
Require Import Bedrock.P256.Specs.

Import Specs.NotationsCustomEntry Specs.coord Specs.point.
Import Crypto.Spec.WeierstrassCurve.
Import Curves.Weierstrass.P256.

Import bedrock2.Syntax bedrock2.NotationsCustomEntry
bedrock2.ZnWords
LittleEndianList
Crypto.Util.ZUtil.Modulo Zdiv ZArith BinInt
BinInt BinNat Init.Byte
PrimeFieldTheorems ModInv
micromega.Lia
coqutil.Byte
Lists.List micromega.Lia
Jacobian
Coq.Strings.String Coq.Lists.List
ProgramLogic WeakestPrecondition
ProgramLogic.Coercions
OfListWord Separation SeparationLogic
letexists
BasicC64Semantics
ListIndexNotations
SepAutoArray
symmetry
PeanoNat micromega.Lia
Tactics
UniquePose
micromega.Lia Word.Properties.

Require Import  Coq.Lists.List.

Import Zbool. (*compat 8.20*)
Import ListIndexNotations.
Local Open Scope list_index_scope.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.

Import (notations) coqutil.Map.Memory.

Import Coq.micromega.Lia.
Import coqutil.Tactics.Tactics.

Local Ltac clear_context_for_adjacent :=
  repeat match goal with |- context[?a] => is_var a; unfold a end; clear.

Definition p256_point_iszero := func! (p_P) ~> z {
  unpack! nz = p256_coord_nonzero(p_P.+$32.+$32);
  z = ~nz
}.


Lemma p256_point_iszero_ok : program_logic_goal_for_function! p256_point_iszero.
Proof.
  cbv [spec_of_fiat_p256_point_iszero].
  repeat straightline.

  rename H0 into Hm.
  cbv [point.to_bytes] in *.
  repeat seprewrite_in_by (@Array.sep_eq_of_list_word_at_app) Hm ltac:(rewrite ?app_length, ?length_coord; trivial; try lia).
  simpl Z.of_nat in *.

  straightline_call; [eexists; ecancel_assumption|]; repeat straightline.

  subst z x0.
  setoid_rewrite word.not_broadcast; rewrite Bool.negb_involutive.
  cbv [point.iszero Jacobian.iszero]; f_equal; case Decidable.dec as [Hz|Hz];
    case (Zmod.eqb_spec (snd (proj1_sig P)) 0); congruence.
Qed.

Definition p256_point_set_zero := func! (p_P) {
  br_memset(p_P, $0, $(3*32))
}.

Lemma p256_point_set_zero_ok : program_logic_goal_for_function! p256_point_set_zero.
Proof.
  cbv [spec_of_p256_point_set_zero].
  repeat straightline.

  cbv [point.to_bytes] in *.

  straightline_call; ssplit.
  { ecancel_assumption. }
  { ZnWords. }
  repeat straightline.

  cbv [fst snd proj1_sig Jacobian.of_affine Jacobian.of_affine_impl W.zero coord.to_bytes].
  rewrite List.le_split_0_r. rewrite <- !repeat_app.
  use_sep_assumption. Morphisms.f_equiv.
Qed.

Definition p256_coord_halve := func!(y, x) {
  stackalloc 32 as mmh;
  unpack! m = br_broadcast_odd(load(x));
  u256_set_p256_minushalf_conditional(mmh, m);
  u256_shr(y, x, $1);
  p256_coord_sub(y, y, mmh)
}.

Local Ltac length_tac :=
  repeat rewrite
    ?length_coord, ?length_point,
    ?app_length, ?firstn_length, ?skipn_length, ?length_le_split, ?length_nil,
    ?Nat.min_l
    by (trivial; lia); trivial; lia.

Lemma p256_coord_halve_ok :
  let '_ := spec_of_p256_coord_sub_nonmont in
  program_logic_goal_for_function! p256_coord_halve.
Proof.
  cbv [spec_of_p256_coord_halve].
  straightline; repeat straightline_cleanup.

  pose proof (conj H3 H4) as Hm; clear H4 H3; pattern m in Hm.
  progress change (?P m) with (id P m) in Hm.
  repeat straightline.
  eapply sep_and_l_fwd in Hm; case Hm as [Hm Hm'].

  letexists; split.
  { cbv [coord.to_bytes] in Hm.
    rewrite <-(firstn_skipn 8 (le_split _ _)), List.firstn_le_split, skipn_le_split, ?Z.shiftr_shiftr in Hm by lia.
    seprewrite_in_by (@Array.sep_eq_of_list_word_at_app) Hm ltac:(rewrite ?length_le_split; trivial; lia).
    seprewrite_in_by (symmetry! @Array.array1_iff_eq_of_list_word_at) Hm ltac:(rewrite ?length_le_split; lia).
    seprewrite_in_by @Scalars.scalar_of_bytes Hm ltac:(rewrite ?length_le_split; lia).
    rewrite le_combine_split in Hm.
    repeat straightline. }

  straightline_call; [eexists; ecancel_assumption|]; repeat straightline.

  seprewrite_in_by Array.array1_iff_eq_of_list_word_at Hm0 ltac:(Lia.lia).

  straightline_call; ssplit; [ ecancel_assumption | trivial | exact eq_refl | ].
  repeat straightline.

  eapply sep_and_r_fwd in H10; case H10 as [Hm3 Hm3'].

  straightline_call; ssplit.
  { eexists. cbv [coord.to_bytes] in *. ecancel_assumption. }
  { cbv [coord.to_bytes] in *. ecancel_assumption. }
  { trivial. }
  { eapply Zmod.unsigned_pos_bound, eq_refl. }
  { etransitivity; try eapply Zmod.unsigned_pos_bound; eapply eq_refl. }
  { ZnWords.ZnWords. }

  repeat straightline.
  rewrite ?Z.pow_1_r in *.

  set (Z.odd _) as b in *.

  eapply WeakestPreconditionProperties.Proper_call; cycle -1;
  [ eapply H2 | .. | intros ? ? ? ?]; ssplit.
  { eexists.
    use_sep_assumption; cancel.
    cancel_seps_at_indices 0%nat 0%nat; [|cancel].

    instantiate (1:=Zmod.of_Z _ (Zmod.unsigned (x*coord.R)%Zmod / 2)).
    rewrite Zmod.unsigned_of_Z, Z.mod_small; trivial.
    specialize (Zmod.unsigned_pos_bound (x*coord.R) eq_refl); clear; PreOmega.Z.to_euclidean_division_equations; lia. }
  { eexists. use_sep_assumption. cancel.
    cancel_seps_at_indices 1%nat 0%nat. { exact eq_refl. }
    cancel. }
  { ecancel_assumption. }
  { length_tac. }

  repeat straightline.

  (* stackdealloc *)
  progress repeat seprewrite_in_by (symmetry! @Array.array1_iff_eq_of_list_word_at) H12 length_tac.
  progress repeat match type of H12 with context [Array.array ptsto _ _ (le_split 32 ?x)] =>
    unique pose proof (length_le_split 32 x) end.
  progress repeat straightline.
  progress repeat seprewrite_in_by (@Array.array1_iff_eq_of_list_word_at) H12 length_tac.

  (* postcondition *)
  use_sep_assumption.
  cancel.
  cancel_seps_at_indices 0%nat 0%nat; [|cancel].
  f_equal.
  f_equal.
  subst x2 b.
  cbv [coord.to_bytes Zmod.mdiv].
  progress Morphisms.f_equiv; [].
  progress Morphisms.f_equiv; [].
  transitivity (x * coord.R * Zmod.inv (1 + 1))%Zmod; [|ring].
  set (x*coord.R)%Zmod as xR; set (Zmod.inv (1 + 1)) as i2.

  (* NOTE: back-and-forth rewrite between Z.modulo and Z.odd *)
  rewrite bits.unsigned_of_Z; rewrite Zmod_mod, Zdiv.Zodd_mod, Z.mod_mod_divide by (apply Divide.Z.divide_pow_le with (n:=1); lia).
  symmetry; rewrite <-(Zmod.of_Z_unsigned xR) at 1; rewrite (Z.div_mod xR 2) at 1 by lia.
  rewrite Div.Z.div_sub_mod_exact, Zdiv.Zmod_odd by lia.

  assert (Zmod.of_Z p256 2 * i2 = Zmod.one)%Zmod as Hi2 by (cbv [i2]; clear; Decidable.vm_decide).
  case Z.odd; cbn [Z.eqb Pos.eqb Zeq_bool Z.compare Pos.compare Pos.compare_cont]; rewrite ?Zmod.of_Z_add, ?Zmod.of_Z_mul; fold (@Zmod.zero p256); fold (@Zmod.one p256); try ring [Hi2].
Qed.

Definition p256_point_add_nz_nz_neq := func! (p_out, p_P, p_Q) ~> ok {
  stackalloc 32 as z1z1;
  stackalloc 32 as z2z2;
  stackalloc 32 as u1;
  stackalloc 32 as u2;
  stackalloc 32 as h;
  stackalloc 32 as s1;
  stackalloc 32 as s2;
  stackalloc 32 as r;
  stackalloc 32 as Hsqr;
  stackalloc 32 as Hcub;
  p256_coord_sqr(z1z1, p_P.+$32.+$32);
  p256_coord_mul(u2, p_Q, z1z1);
  p256_coord_sqr(z2z2, p_Q.+$32.+$32);
  p256_coord_mul(u1, p_P, z2z2);
  p256_coord_sub(h, u2, u1);
  p256_coord_mul(s2, p_P.+$32.+$32, z1z1);
  p256_coord_mul(p_out.+$32.+$32, h, p_P.+$32.+$32);
  p256_coord_mul(p_out.+$32.+$32, p_out.+$32.+$32, p_Q.+$32.+$32);
  p256_coord_mul(s2, s2, p_Q.+$32);
  p256_coord_mul(s1, p_Q.+$32.+$32, z2z2);
  p256_coord_mul(s1, s1, p_P.+$32);
  p256_coord_sub(r, s2, s1);
  p256_coord_sqr(Hsqr, h);
  p256_coord_sqr(p_out, r);
  p256_coord_mul(Hcub, Hsqr, h);
  p256_coord_mul(u2, u1, Hsqr);

  unpack! different_x = p256_coord_nonzero(Hcub);
  unpack! different_y = p256_coord_nonzero(p_out);
  unpack! ok = br_value_barrier(different_x | different_y);

  p256_coord_sub(p_out, p_out, Hcub);
  p256_coord_sub(p_out, p_out, u2);
  p256_coord_sub(p_out, p_out, u2);
  p256_coord_sub(h, u2, p_out);
  p256_coord_mul(s2, Hcub, s1);
  p256_coord_mul(h, h, r);
  p256_coord_sub(p_out.+$32, h, s2)
}.

Lemma p256_point_add_nz_nz_neq_ok : program_logic_goal_for_function! p256_point_add_nz_nz_neq.
Proof.
  cbv [spec_of_p256_point_add_nz_nz_neq].
  straightline; repeat straightline_cleanup.
  destruct P as (((x1 & y1) & z1) & p1),  Q as (((x2 & y2) & z2) & p2);
    cbv [proj1_sig proj2_sig fst snd point.to_bytes] in * |-.
  repeat seprewrite_in_by Array.sep_eq_of_list_word_at_app H25
     ltac:(rewrite ?app_length, ?length_coord; trivial; try Lia.lia).

  repeat straightline.
  repeat seprewrite_in_by Array.array1_iff_eq_of_list_word_at H25 ltac:(Lia.lia).

  rewrite <-(firstn_skipn 32 out) in H25.
  rewrite <-(firstn_skipn 32 (skipn _ out)) in H25.
  rewrite ?skipn_skipn in H25.
rewrite ?app_length, ?length_coord in *.
  repeat seprewrite_in_by Array.sep_eq_of_list_word_at_app H25 (* WHY does first rewrite take 0.1s? *)
    ltac:(repeat rewrite ?app_length, ?firstn_length, ?skipn_length, ?Nat.min_l; try Lia.lia; trivial).

  progress change (Z.of_nat 32) with 32 in *.

  repeat (straightline_call; ssplit;
    [ solve [repeat match goal with
      | |- True => exact I
      | |- exists _, _ => letexists
      | |- _ => progress rewrite ?length_coord, ?firstn_length, ?skipn_length; ZnWords
      | _ => ecancel_assumption
      end] ..
    | repeat straightline ]).

  (* stackdealloc *)
  progress repeat seprewrite_in_by (symmetry! @Array.array1_iff_eq_of_list_word_at) H93 ltac:(rewrite ?length_coord; Lia.lia).
  progress repeat match type of H93 with context [Array.array ptsto _ _ (coord.to_bytes ?x)] =>
    unique pose proof (length_coord x) end.
  repeat straightline.
  progress repeat seprewrite_in_by (@Array.array1_iff_eq_of_list_word_at) H93 ltac:(rewrite ?length_coord; Lia.lia).

  (* postcondition *)
  eexists; ssplit.
  {
    cbv [proj1_sig proj2_sig fst snd point.to_bytes].
    repeat seprewrite_in_by Array.list_word_at_app_of_adjacent_eq H93 ltac:(rewrite ?app_length, ?length_coord; clear_context_for_adjacent; listZnWords).
    (* other direction: repeat seprewrite_by Array.sep_eq_of_list_word_at_app ltac:(rewrite ?length_coord, ?app_length; trivial; try Lia.lia). *)
    ecancel_assumption. }
  { rewrite ?app_length, ?length_point, ?length_coord; trivial. }

  case (Zmod.eqb_spec x3 (bits.of_Z _ 0)); subst x3; rewrite word.lor_0_iff; [right|left]; split; trivial.
  { case H121 as [Hx Hy].
    subst x x0.
    rewrite !(word.broadcast_0_iff _ width_pos) in *.
    rewrite !Bool.negb_false_iff, !Zmod.eqb_eq in *.
    cbv [fst snd Jacobian.eq Jacobian.iszero proj1_sig] in *.
    case Decidable.dec; intros; try contradiction; split; trivial.
    rewrite Hierarchy.commutative in Hx.
    rewrite <-!Zmod.pow_succ_nonneg_r in Hx, Hy by lia; simpl Z.succ in Hx, Hy.
    rewrite Zmod.pow_0_iff, Ring.sub_zero_iff in Hx, Hy by (lia||exact _).
    rewrite ?Zmod.pow_3_r, ?Zmod.pow_2_r in Hx.
    rewrite ?Zmod.pow_3_r, ?Zmod.pow_2_r in Hy.
    split; Field.fsatz. }
  { unshelve eexists ?[pfPneqQ].
    { intros HX; cbv [Jacobian.eq Jacobian.iszero proj1_sig fst snd] in H122, H123, HX.
      destruct Decidable.dec in HX; try contradiction; case HX as (Hz&Hx&Hy).
      apply H121. subst x x0.
      rewrite !(word.broadcast_0_iff _ width_pos) in *.
      rewrite !Bool.negb_false_iff, !Zmod.eqb_eq.
      rewrite ?Zmod.pow_3_r, ?Zmod.pow_2_r, ?Hx, ?Hy, ?(proj2 (Ring.sub_zero_iff _ _)); ssplit; (ring || Field.fsatz). }
    cbv [Jacobian.add_inequal_nz_nz point.to_bytes]; cbn [fst snd proj1_sig].
    rewrite ?Zmod.pow_3_r, ?Zmod.pow_2_r.
    trivial. }
Qed.

Definition p256_point_add_vartime_if_doubling := func!(p_out, p_P, p_Q) {
  unpack! zeroP = p256_point_iszero(p_P);
  unpack! zeroQ = p256_point_iszero(p_Q);
  stackalloc (3*32) as p_tmp;
  unpack! ok = p256_point_add_nz_nz_neq(p_tmp, p_P, p_Q);
  unpack! ok = br_declassify(zeroP | zeroQ | ok);
  stackalloc (3*32) as p_sel;
  br_memset(p_sel, $0, $(3*32));
  br_memcxor(p_sel, p_tmp, $(3*32), ~zeroP & ~zeroQ);
  br_memcxor(p_sel, p_P,   $(3*32), ~zeroP &  zeroQ);
  br_memcxor(p_sel, p_Q,   $(3*32),  zeroP & ~zeroQ);
  if !ok { p256_point_double(p_sel, p_P) };
  br_memcpy(p_out, p_sel, $(3*32))
}.

#[local] Ltac ensure_map m := lazymatch type of m with | @Interface.map.rep _ _ _ => true | _ => false end.
#[local] Ltac newest_memory_hyp := match goal with | H: ?G ?m |- _ =>
match (ensure_map m) with true => H | false => fail end end.

Import memcpy.
Lemma p256_point_add_vartime_if_doubling_ok :
  let spec := spec_of_p256_point_add_vartime_if_doubling in
  program_logic_goal_for_function! p256_point_add_vartime_if_doubling.
Proof.
  cbv [spec_of_p256_point_add_vartime_if_doubling].
  repeat straightline.
  pose proof (length_point P) as HlengthP. pose proof (length_point Q) as HlengthQ.
  straightline_call; repeat straightline. (*iszero*)
  { eexists. ecancel_assumption. }
  straightline_call; repeat straightline. (*iszero*)
  { eexists. ecancel_assumption. }
  (* stackalloc *)
  seprewrite_in_by (@Array.array1_iff_eq_of_list_word_at) ltac:(newest_memory_hyp) ltac:(lia).
  straightline_call; ssplit. (*add*)
  { ecancel_assumption. }
  { lia. }
  repeat straightline.
  straightline_call; repeat straightline (* br_declassify *).
  (* stackalloc *)
  seprewrite_in_by (@Array.array1_iff_eq_of_list_word_at) ltac:(newest_memory_hyp) ltac:(lia).
  straightline_call; ssplit. (* memset *)
  { ecancel_assumption. }
  { ZnWords. }
  repeat straightline.
  straightline_call; repeat straightline; ssplit (* memcxor *).
  { ecancel_assumption. }
  { rewrite ?repeat_length; trivial. }
  { ZnWords. }
  straightline_call; repeat straightline; ssplit (* memcxor *).
  { ecancel_assumption. }
  { rewrite ?repeat_length; trivial. }
  { ZnWords. }
  straightline_call; repeat straightline; ssplit (* memcxor *).
  { ecancel_assumption. }
  { rewrite ?repeat_length; trivial. }
  { ZnWords. }
  subst x x0 x3.
  eexists; ssplit; repeat straightline. (* if ok *)
  { straightline_call; repeat straightline; ssplit (* memcpy *).
    { ecancel_assumption. }
    { ZnWords. }
    { trivial. }
    { clear; ZnWords. }
    repeat straightline.
    (* stackdealloc *)
    progress repeat seprewrite_in_by (symmetry! @Array.array1_iff_eq_of_list_word_at) ltac:(newest_memory_hyp)
        ltac:(rewrite ?length_point in *; lia || ZnWords).
    assert (Datatypes.length x6 = 96%nat) by ZnWords.ZnWords.
    repeat straightline.
    progress repeat seprewrite_in_by (@Array.array1_iff_eq_of_list_word_at)
        ltac:(newest_memory_hyp) ltac:(lia || ZnWords.ZnWords).
    let Hzero := match goal with H: _ <> 0 |- _ => H end in
      rewrite <-(Zmod.unsigned_0 (2 ^ 64)), !Zmod.unsigned_inj_iff in Hzero by exact _;
      rewrite !word.lor_0_iff, !(word.broadcast_0_iff _ width_pos) in Hzero.
    destruct (iszero P) eqn:HP, (iszero Q) eqn:HQ in *; try intuition discriminate;
      repeat match goal with
             | H : _ = _ -> _ |- _ => specialize (H eq_refl)
             | H : ?x = ?y -> _ |- _ => assert (x = y -> False) as _ by inversion 1; clear H
             end;
      subst x4; subst x5; subst x6;
      rewrite ?Byte.map_xor_0_l in * by (ZnWords).
    { (* 0 + 0 *)
      eexists (exist _ (0,0,0)%Zmod I); split.
      { use_sep_assumption; cancel. reflexivity. }
      apply Decidable.dec_bool, Jacobian.iszero_iff in HP.
      apply Decidable.dec_bool, Jacobian.iszero_iff in HQ.
      rewrite Jacobian.eq_iff, Jacobian.to_affine_add, HP, HQ.
      exact I. }
    { (* 0 + Q *)
      eexists; split. { ecancel_assumption. }
      apply Decidable.dec_bool, Jacobian.iszero_iff in HP.
      rewrite Jacobian.eq_iff, Jacobian.to_affine_add, HP.
      symmetry.
      eapply Hierarchy.left_identity. }
    { (* P + 0 *)
      eexists; split. { ecancel_assumption. }
      apply Decidable.dec_bool, Jacobian.iszero_iff in HQ.
      rewrite Jacobian.eq_iff, Jacobian.to_affine_add, HQ.
      symmetry.
      unshelve eapply Hierarchy.right_identity. }
    { (* nz + nz' *)
      rewrite <-Bool.not_true_iff_false in HP, HQ.
      (* Decidable.dec_iff? *)
      cbv [iszero] in HP, HQ; case Decidable.dec in HP; case Decidable.dec in HQ; try congruence.
      match goal with H : ~ Jacobian.iszero ?P -> _ |- _ =>
        destruct (H ltac:(trivial) ltac:(trivial)) as [HE|]; [|intuition fail] end.
      case HE as [_ (?&HE)].
      repeat straightline_cleanup.
      eexists; split; [ecancel_assumption|].
      rewrite Jacobian.eq_iff, Jacobian.to_affine_add, Jacobian.to_affine_add_inequal_nz_nz; trivial; reflexivity. } }
  { (* if !ok *)
    rewrite <-(Zmod.unsigned_0 (2 ^ 64)), !Zmod.unsigned_inj_iff in H27 by exact _.
    rewrite !word.lor_0_iff, !(word.broadcast_0_iff _ width_pos) in H27.
    case H27 as ((HP&HQ)&->); rewrite ?HP, ?HQ in *;
      repeat match goal with
             | H : _ = _ -> _ |- _ => specialize (H eq_refl)
             | H : ?x = ?y -> _ |- _ => assert (x = y -> False) as _ by inversion 1; clear H
             end;
      subst x4; subst x5; subst x6;
      rewrite ?Byte.map_xor_0_l in * by (rewrite ?length_point; ZnWords.ZnWords).
    rewrite <-Bool.not_true_iff_false in HP, HQ.
    cbv [iszero] in HP, HQ; case Decidable.dec in HP; case Decidable.dec in HQ; try congruence.
    case (H19 ltac:(trivial) ltac:(trivial)) as [[HE ?]|[? HE]]; [case (HE eq_refl)|].

    straightline_call; repeat straightline.
    { split. { ecancel_assumption. }
      rewrite ?map_length, ?combine_length, ?repeat_length.
      rewrite H18, length_point. clear; reflexivity. }

    straightline_call; repeat straightline; ssplit (* memcpy *).
    { ecancel_assumption. }
    { rewrite H10, length_point; trivial. }
    { trivial. }
    { clear; ZnWords.ZnWords. }
    repeat straightline.
    (* stackdealloc *)
    progress repeat seprewrite_in_by (symmetry! @Array.array1_iff_eq_of_list_word_at)
        ltac:(newest_memory_hyp) ltac:(rewrite ?length_point in *; lia || ZnWords.ZnWords).
    progress repeat match goal with H : context [Array.array ptsto _ _ (point.to_bytes ?x)] |- _ =>
    unique pose proof (length_point x) end.
    repeat straightline.
    progress repeat seprewrite_in_by (@Array.array1_iff_eq_of_list_word_at)
        ltac:(newest_memory_hyp) ltac:(rewrite ?length_point in *; lia || ZnWords.ZnWords).

    eexists; ssplit. { ecancel_assumption. }
    rewrite <-HE, <-Jacobian.double_minus_3_eq_double.
    rewrite Jacobian.eq_iff, Jacobian.to_affine_double, Jacobian.to_affine_add.
    reflexivity. }
Qed.

Lemma p256_point_add_constant_time_ok :
  let spec := spec_of_p256_point_add_constant_time in
  program_logic_goal_for_function! p256_point_add_vartime_if_doubling.
Proof.
  unfold spec_of_p256_point_add_constant_time.
  pose proof p256_point_add_vartime_if_doubling_ok as Hvartime.
  unfold spec_of_p256_point_add_vartime_if_doubling in Hvartime.
  cbv [program_logic_goal_for] in *.
  do 21 intros ?. intros (?, (?, ?)).
  eapply Semantics.weaken_call.
  { eapply Hvartime; try trivial. split; eassumption. }
  cbv [id]. intros. assumption.
Qed.

Definition p256_point_double := func!(out, in1) {
  stackalloc 32 as D;
  stackalloc 32 as A;
  stackalloc 32 as tmp;
  p256_coord_add(D, in1.+$32, in1.+$32);
  p256_coord_sqr(tmp, in1.+$32.+$32);
  p256_coord_sqr(D, D);
  p256_coord_mul(out.+$32.+$32, in1.+$32.+$32, in1.+$32);
  p256_coord_add(out.+$32.+$32, out.+$32.+$32, out.+$32.+$32);
  p256_coord_add(A, in1, tmp);
  p256_coord_sub(tmp, in1, tmp);
  { stackalloc 32 as t2; p256_coord_add(t2, tmp, tmp); p256_coord_add(tmp, t2, tmp) };
  p256_coord_sqr(out.+$32, D);
  p256_coord_mul(A, A, tmp);
  p256_coord_mul(D, D, in1);
  p256_coord_sqr(out, A);
  p256_coord_add(tmp, D, D);
  p256_coord_sub(out, out, tmp);
  p256_coord_sub(D, D, out);
  p256_coord_mul(D, D, A);
  p256_coord_halve(out.+$32, out.+$32);
  p256_coord_sub(out.+$32, D, out.+$32)
}.

Lemma p256_point_double_ok : program_logic_goal_for_function! p256_point_double.
Proof.
  cbv [spec_of_p256_point_double].
  straightline; repeat straightline_cleanup.
  destruct P as (((x1 & y1) & z1) & p1);
    cbv [proj1_sig proj2_sig fst snd point.to_bytes] in * |-.
  progress repeat seprewrite_in_by Array.sep_eq_of_list_word_at_app H18
     ltac:(rewrite ?app_length, ?length_coord; trivial; try Lia.lia).

  repeat straightline.
  repeat seprewrite_in_by Array.array1_iff_eq_of_list_word_at H18 ltac:(Lia.lia).

  rewrite <-(firstn_skipn 32 out) in H18.
  rewrite <-(firstn_skipn 32 (skipn _ out)) in H18.
  rewrite !skipn_skipn in H18.
rewrite ?app_length, ?length_coord in *.
  progress repeat seprewrite_in_by Array.sep_eq_of_list_word_at_app H18
    ltac:(repeat rewrite ?app_length, ?firstn_length, ?skipn_length, ?Nat.min_l; try Lia.lia; trivial).

  progress change (Z.of_nat 32) with 32 in *.

  progress repeat (set (List.skipn  _ _) in H18 || set (List.firstn  _ _) in H18).

  progress repeat (straightline_call; ssplit;
    [ solve [repeat match goal with
      | |- True => exact I
      | |- exists _, _ => letexists
      | |- _ =>
          repeat match goal with x := _ : list _ |- _ => subst x end;
          progress rewrite ?length_coord, ?firstn_length, ?skipn_length; lia
      | _ => ecancel_assumption
      end] ..
    | repeat straightline ]).

  (* stackalloc *)
  repeat seprewrite_in_by Array.array1_iff_eq_of_list_word_at H42 ltac:(Lia.lia).

  progress repeat (straightline_call; ssplit;
    [ solve [repeat match goal with
      | |- True => exact I
      | |- exists _, _ => letexists
      | |- _ =>
          repeat match goal with x := _ : list _ |- _ => subst x end;
          progress rewrite ?length_coord, ?firstn_length, ?skipn_length; lia
      | _ => ecancel_assumption
      end] ..
    | repeat straightline ]).

  (* stackdealloc *)
  progress repeat seprewrite_in_by (symmetry! @Array.array1_iff_eq_of_list_word_at) H50 ltac:(rewrite ?length_coord; Lia.lia).
  progress repeat match type of H50 with context [Array.array ptsto _ _ (coord.to_bytes ?x)] =>
    unique pose proof (length_coord x) end.
  repeat straightline.
  progress repeat seprewrite_in_by (@Array.array1_iff_eq_of_list_word_at) H50 ltac:(rewrite ?length_coord; Lia.lia).

  progress repeat (straightline_call; ssplit;
    [ solve [repeat match goal with
      | |- True => exact I
      | |- exists _, _ => letexists
      | |- _ =>
          repeat match goal with x := _ : list _ |- _ => subst x end;
          progress rewrite ?length_coord, ?firstn_length, ?skipn_length; lia
      | _ => ecancel_assumption
      end] ..
    | repeat straightline ]).

  (* stackdealloc *)
  progress repeat seprewrite_in_by (symmetry! @Array.array1_iff_eq_of_list_word_at) H69 ltac:(rewrite ?length_coord; Lia.lia).
  progress repeat match type of H69 with context [Array.array ptsto _ _ (coord.to_bytes ?x)] =>
    unique pose proof (length_coord x) end.
  repeat straightline.
  progress repeat seprewrite_in_by (@Array.array1_iff_eq_of_list_word_at) H69 ltac:(rewrite ?length_coord; Lia.lia).

  (* postcondition *)

  cbv [proj1_sig proj2_sig fst snd point.to_bytes Jacobian.double_minus_3 Jacobian.double_minus3_impl Jacobian.Fsquare Jacobian.Ftriple Jacobian.Fhalve ].
  progress repeat seprewrite_in_by Array.list_word_at_app_of_adjacent_eq H69 ltac:(rewrite ?app_length, ?length_coord; clear_context_for_adjacent; listZnWords).
  rewrite ?Zmod.pow_3_r, ?Zmod.pow_2_r in H69.
  ecancel_assumption.
Qed.

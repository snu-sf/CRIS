From CRIS.common Require Import CRIS.
From iris.algebra Require Import coPset.

Class localWInvGS `{!crisG Γ Σ α β τ _S _I} := LocalWInvGS {
  local_winv_enabled_name : gname;
  local_winv_invariant_name : gname;
}.

Definition local_winv_invGpreS `{!crisG Γ Σ α β τ _S _I, !localWInvGS} :
    invGpreS Γ Σ α :=
  Build_invGpreS (invGpreS_E (invGpreS:=invG))
    (invGpreS_I (invGpreS:=invG)).

Definition local_winv_invGS `{!crisG Γ Σ α β τ _S _I, !localWInvGS} :
    invGS Γ Σ α :=
  Build_invGS local_winv_invGpreS local_winv_enabled_name local_winv_invariant_name.

Class localWInvSynGS `{!crisG Γ Σ α β τ _S _I, !localWInvGS} := LocalWInvSynGS {
  #[local] local_winv_ownI_inG :: inG ownIRA Γ;
  local_winv_ownI_inG_eq :
    @in_subG Γ Σ ownIRA local_winv_ownI_inG (subG_subHG Γ Σ _S) =
    invGpreS_I (invGpreS:=local_winv_invGpreS);
}.

Class LocalInvOpen (n m : level) (N : namespace) (E Ew : coPset) : Prop :=
  local_inv_open : n < m ∧ (↑N : coPset) ⊆ E ∧ E ⊆ Ew.

Global Hint Extern 1 (LocalInvOpen _ _ _ _ _) =>
  red; split;
  [first [assumption|cbv; lia]
  |split; [first [solve_ndisj|set_solver]|set_solver]]
  : typeclass_instances.

Section local_winv.
  Context `{!crisG Γ Σ α β τ _S _I, !localWInvGS}.

  Definition local_ownE (E : coPset) : iProp Σ :=
    @ownE Γ Σ _S α local_winv_invGS E.
  Definition local_wsats (m : level) (E : coPset) : iProp Σ :=
    @wsats Γ Σ α β local_winv_invGS _S m E.

  Definition local_winv (m : level) (Ew E : coPset) : iProp Σ :=
    local_ownE E ∗ local_wsats m Ew.

  Definition local_inv {n : level} (N : namespace) (P : GTerm.t n) : iProp Σ :=
    @inv Γ Σ α local_winv_invGS n N P.
  Definition syn_local_inv `{!localWInvSynGS} {n : level}
      (N : namespace) (P : GTerm.t n) : GTerm.t n :=
    (∃ i : τ{⇣positive}%SAT,
      ⌜i ∈ (↑N : coPset)⌝ ∧
      @SPropiProp.syn_own Γ α _ ownIRA local_winv_ownI_inG n
        (@invariant_name Γ Σ α local_winv_invGS) (@ownIR α n i P))%SAT.
  Global Instance SLRed_local_inv `{!localWInvSynGS} {n : level} N (P : GTerm.t n) :
    SLRed n (syn_local_inv N P) (local_inv N P).
  Proof.
    rewrite /syn_local_inv /local_inv invariants.inv_eq /invariants.inv_def /ownI.
    eapply SPropBi.exist_red_ST. intros i.
    eapply SPropBi.and_red; [apply SPropBi.pure_red|].
    rewrite -local_winv_ownI_inG_eq. apply SPropiProp.own_red.
  Qed.

  Global Instance local_inv_persistent {n : level} N (P : GTerm.t n) :
    Persistent (local_inv N P).
  Proof. rewrite /local_inv; apply _. Qed.

  Lemma local_winv_ownE_subset m Ew E E' :
    E' ⊆ E →
    local_winv m Ew E ⊢ local_ownE E' ∗ (local_ownE E' -∗ local_winv m Ew E).
  Proof.
    rewrite /local_winv /local_ownE.
    iIntros (Hsub) "[HE HW]".
    iPoseProof (@ownE_subset Γ Σ _S α local_winv_invGS E' E
      with "HE") as "[HE Hclose]"; first done.
    iFrame. iIntros "HE". iFrame. iApply "Hclose"; done.
  Qed.

  Lemma local_inv_alloc {n : level} (P : GTerm.t n) m Ew E N :
    n < m →
    ↑N ⊆ Ew →
    ↑N ⊆ E →
    ⟦P⟧ -∗ local_winv m Ew E ==∗
      local_inv N P ∗ local_winv m Ew E.
  Proof.
    iIntros (Hlt HNw HNe) "HP [HE HW]".
    rewrite /local_inv /local_winv /local_wsats.
    iDestruct "HW" as "[Hauth Hwsatl]".
    iPoseProof (@wsatl_acc Γ Σ α β local_winv_invGS _S n m Ew Hlt with "Hwsatl")
      as "[Hwsat Hwsatl_close]".
    iMod (@wsat_ownI_alloc Γ Σ α β local_winv_invGS _S n Ew (↑N) P with "[Hwsat HP]")
      as "[[%i [%Hi #Hinv]] Hwsat]".
    { apply coPset_infinite_finite, nclose_infinite. }
    { done. }
    { iFrame. }
    iModIntro. iSplitL "Hinv".
    { rewrite invariants.inv_eq /invariants.inv_def. eauto. }
    rewrite /local_winv /local_wsats. iFrame "HE Hauth".
    iApply "Hwsatl_close". done.
  Qed.

  Lemma local_inv_acc {n : level} m Ew E N (P : GTerm.t n) :
    n < m →
    ↑N ⊆ E →
    E ⊆ Ew →
    local_inv N P -∗ local_winv m Ew E -∗
      ⟦P⟧ ∗ local_winv m Ew (E∖↑N) ∗
      (⟦P⟧ -∗ local_winv m Ew (E∖↑N) -∗ local_winv m Ew E).
  Proof.
    iIntros (Hlt HNE HEw) "#Hinv [HE HW]".
    rewrite /local_inv invariants.inv_eq /invariants.inv_def.
    iDestruct "Hinv" as (i) "[%Hi #HownI]".
    assert (HiEw : i ∈ Ew) by set_solver.
    rewrite /local_winv /local_wsats.
    iDestruct "HW" as "[Hauth Hwsatl]".
    iPoseProof (@wsatl_acc Γ Σ α β local_winv_invGS _S n m Ew Hlt with "Hwsatl")
      as "[Hwsat Hwsatl_close]".
    rewrite [E as X in local_ownE X](union_difference_L (↑N) E); last set_solver.
    rewrite /local_ownE @ownE_op; last set_solver.
    iDestruct "HE" as "[HN HEout]".
    iPoseProof (@ownE_subset Γ Σ _S α local_winv_invGS {[i]} (↑N) with "HN")
      as "[HiE HNclose]"; first set_solver.
    iPoseProof (@wsat_ownI_open Γ Σ α β local_winv_invGS _S n i Ew P HiEw
      with "[HownI Hwsat HiE]") as "[HP [Hwsat HD]]"; first by iFrame.
    iFrame "HP".
    iSplitL "HEout Hauth Hwsat Hwsatl_close".
    { rewrite /local_winv /local_wsats.
      iFrame "Hauth".
      iFrame "HEout".
      iApply "Hwsatl_close". done. }
    iIntros "HP [HE' HW]".
    rewrite /local_winv /local_wsats.
    iDestruct "HW" as "[Hauth Hwsatl]".
    iPoseProof (@wsatl_acc Γ Σ α β local_winv_invGS _S n m Ew Hlt with "Hwsatl")
      as "[Hwsat Hwsatl_close]".
    iPoseProof (@wsat_ownI_close Γ Σ α β local_winv_invGS _S n Ew i P HiEw with "[Hwsat HP HD]")
      as "[Hwsat HiE]"; first by iFrame.
    iPoseProof ("HNclose" with "HiE") as "HN".
    iFrame "HN HE' Hauth".
    iApply "Hwsatl_close". done.
  Qed.

  Global Instance into_inv_local_inv {n : level} N (P : GTerm.t n) :
    IntoInv (local_inv N P) N := {}.

  Global Instance frame_local_winv_open {n : level} m N E Ew
      `{!LocalInvOpen n m N E Ew} :
    Frame false
      (local_winv m Ew E)
      ((local_winv m Ew E ∗
        ⌜n < m ∧ (↑N : coPset) ⊆ E ∧ E ⊆ Ew⌝)%I)
      emp | 5.
  Proof.
    rewrite /Frame /= (bi.pure_True _ local_inv_open) right_id.
    done.
  Qed.

  (* [iInv] specializes [Pin] after selecting [ElimInv], so the supplied
     [local_winv] must determine the masks before these conditions are proved. *)
  Global Instance elim_inv_local_inv {n : level} m Ew E N
      (p : GTerm.t n) (P Q : iProp Σ) `{!SLRed n p P} :
    ElimInv (X:=unit) True
      (local_inv N p)
      ((local_winv m Ew E ∗ ⌜n < m ∧ ↑N ⊆ E ∧ E ⊆ Ew⌝)%I)
      (λ _, (P ∗ local_winv m Ew (E ∖ ↑N))%I)
      (Some (λ _,
        (P -∗ local_winv m Ew (E ∖ ↑N) -∗ local_winv m Ew E)%I))
      Q (λ _, Q).
  Proof.
    rewrite /ElimInv.
    iIntros (_) "(#Hinv & (Hlw & %Hcond) & Hcont)".
    destruct Hcond as (Hlt & HNE & HEw).
    iPoseProof (local_inv_acc m Ew E N p with "Hinv Hlw")
      as "(HP & Hlw & Hclose)"; [done|done|done|].
    rewrite sl_red.
    iApply ("Hcont" $! tt). iFrame.
  Qed.
End local_winv.

Definition local_winv_init_cond `{!crisG Γ Σ α β τ _S _I, !localWInvGS} : iProp Σ :=
  local_winv 1 ⊤ ⊤.

Lemma local_winv_alloc `{!crisG Γ Σ α β τ Hsub Hinv} :
  ⊢ o=> ∃ (_ : localWInvGS), local_winv_init_cond.
Proof.
  iMod (own_alloc (CoPset ⊤)) as "[%γe HE]"; first done.
  iMod (@own_alloc ownIRA Σ (invGpreS_I (invGpreS:=invG))
      ((λ _, allocs.allocs_auth _ (const True)) : ownIRA)) as "[%γi HI]"; first done.
  pose (LocalWInvGS Γ Σ α β τ Hsub Hinv crisG0 γe γi) as Hlw.
  pose (Hlocal := @local_winv_invGS Γ Σ α β τ Hsub Hinv crisG0 Hlw).
  iExists Hlw.
  rewrite /local_winv_init_cond /local_winv /local_ownE /local_wsats /=.
  iSplitL "HE".
  { rewrite /ownE /=. done. }
  iAssert (@wsats Γ Σ α β Hlocal Hsub 0 ⊤) with "[HI]" as "HW".
  { iSplitL "HI".
    { rewrite /wsat_auth /invariant_name /=. done. }
    rewrite /wsatl /=. done. }
  iMod (@wsats_mon Γ Σ α β Hlocal Hsub 0 1 ⊤ with "HW") as "HW"; first lia.
  done.
Qed.

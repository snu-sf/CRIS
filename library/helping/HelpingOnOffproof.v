From CRIS.common Require Import CRIS.
From CRIS.modules Require Import LMod SMod.
From CRIS.simulations.gsim Require Import
  GSim GSimAdequacy GSimTactics GSimAux GSimMod.
From CRIS.filter Require Import CallFilter.
From CRIS.scheduler Require Import SchHeader SchI SchA.
From CRIS.helping Require Export HelpingOnOffBase.
From CRIS.helping Require Import
  HelpingOnOffAux HelpingOnOffResource
  HelpingOnOffOwner HelpingOnOffHelper HelpingOnOffOrdinary.

Section HelpingOnOff.
  Import HelpingOn.
  Context `{!crisG Γ Σ α β τ _S _I, !schGS, !helpingGS}.
  Context (mn : string) (msk : gset string).
  Context (jobs : SAny.t → itree crisE (SAny.t + SAny.t)).

  Local Notation mod_src :=
    (HelpingOff.t mn jobs ★ CFilter.filter msk SchI.t).
  Local Notation mod_tgt :=
    (HelpingOn.t mn jobs ★ CFilter.filter msk SchI.t).
  Local Notation wf_src := (helping_onoff_wf_src mn msk jobs).
  Local Notation help_rel := (help_rel mn msk jobs).
  Local Notation help_rel_eq := (help_rel_eq mn msk jobs).

  Lemma helping_onoff_correct :
    Helping.exports mn ⊆ msk →
    help_erasure_init_cond ⊢ ctx_refines mod_tgt mod_src.
  Proof using H.
    intros Hmsk. iIntros "Hauth %ctx".
    iApply (gsim_closed_adequacy (mod_tgt ★ ctx) (mod_src ★ ctx)).
    iApply (gsim_mod_intro (mod_src ★ ctx) (mod_tgt ★ ctx)
      help_erasure_init_cond); last done.
    intros WF; split; first by apply wf_src.

    intros rt rs VALID_rs SPLIT.
    assert (Hinit : Own rs ⊢ |==> Own rt ∗ help_erasure_init_cond).
    { iIntros "Hrs". iDestruct (SPLIT with "Hrs") as "[Hrt [Hauth _]]".
      iModIntro. iFrame. }
    pose proof (res_rel_init rt rs VALID_rs Hinit) as Hres0.
    clear SPLIT Hinit.
    rewrite /LMod.compile /ITree.map /LModTr.trans /LModTr.interp_callE /=.
    destruct (Mod.fnsems ctx !! entry) as [[[mskctx bd]|]|] eqn:FIND;
      cycle 1.
    { simpl_map. ginit. gstep_s. ss. }
    { rewrite {1}/Mod.fnsems {1}/Mod.add !lookup_fmap lookup_omap
        lookup_union_with FIND lookup_fnsems_None //.
      ginit. gstep_s. ss. }

    simpl_map; s. ired.
    rewrite /SB.sandbox_body /ModTr.trans_fnsem /ModTr.trans /=.
    ginit. guclo bindC_spec. econs; cycle 1.
    { instantiate (1 := λ r_s r_t, r_s.2 = r_t.2).
      ii; gstep; ss. subst; econs; econs; ss. }

    rewrite /HelpingOff.t /HelpingOn.t /SchI.t; ss.
    rewrite left_id_L.
    set (st_src := union_with _ _ _) at 1.
    set (st_tgt := union_with _ _ _).
    set (tp_src := (0, [_])) at 1.
    set (tp_tgt := (0, [_])).
    cut (helping_sim_inv mn msk jobs
      rt rs st_src st_tgt tp_src tp_tgt); cycle 1.
    { rewrite /helping_sim_inv.
      eexists [(_, _, None)], _, _, _, _, ∅.
      esplits; subst st_src st_tgt; ss; repeat f_equal; ss.
      { rr; ss; split; first econs.
        splits.
        { exists (const None); splits;
            [intros ?? [? [? ?]]|intros ?|intros ???]; ss.
          destruct stid; ss; split; intros []; ss. }
        { intros stid0 ??? Howner. destruct stid0; cbn in Howner;
            discriminate. }
        { intros ???; clarify. }
      }
      { intros ???? [-> In]%list_lookup_singleton_Some; clarify;
          split; last done.
        ides (bd ()↑).
        { by rewrite ?SBRed.ret ?interpV_ret; econs. }
        { eapply (help_rel_eq _ _ (λ x, Ret x) (λ x, Ret x));
            eauto; try by grind.
          { eapply Mod.add_wf_inv in WF as
              [? [? [? [? [Hnd ?]]%NoDup_app]]].
            hexploit (Mod.well_scoped_fns ctx);
              rewrite map_Forall_lookup =>
              /(_ entry (mskctx, bd)).
            rewrite lookup_omap FIND => /(_ eq_refl) [Hput Hget];
              split.
            { intros ? ?%Hget; rewrite elem_of_app; ss; ii;
                exfalso; eapply Hnd; eauto.
              rewrite sorting.merge_sort_Permutation;
                rewrite elem_of_cons; des; [right|left]; set_solver. }
            { intros ? ? ?%Hput; rewrite elem_of_app; ss; ii;
                exfalso; eapply Hnd; eauto.
              rewrite sorting.merge_sort_Permutation;
                rewrite elem_of_cons; des; [right|left]; set_solver. }
          }
          { by i; rewrite ?interpV_ret; econs. }
        }
        { eapply (help_rel_eq _ _ (λ x, Ret x) (λ x, Ret x));
            eauto; try by grind.
          { eapply Mod.add_wf_inv in WF as
              [? [? [? [? [Hnd ?]]%NoDup_app]]].
            hexploit (Mod.well_scoped_fns ctx);
              rewrite map_Forall_lookup =>
              /(_ entry (mskctx, bd)).
            rewrite lookup_omap FIND => /(_ eq_refl) [Hput Hget];
              split.
            { intros ? ?%Hget; rewrite elem_of_app; ss; ii;
                exfalso; eapply Hnd; eauto.
              rewrite sorting.merge_sort_Permutation;
                rewrite elem_of_cons; des; [right|left]; set_solver. }
            { intros ? ? ?%Hput; rewrite elem_of_app; ss; ii;
                exfalso; eapply Hnd; eauto.
              rewrite sorting.merge_sort_Permutation;
                rewrite elem_of_cons; des; [right|left]; set_solver. }
          }
          { by i; rewrite ?interpV_ret; econs. }
        }
      }
      { apply wf_src in WF; inv WF; hexploit (Mod.nodup_init); eauto. }
      { inv WF; hexploit (Mod.nodup_init); eauto. }
    }
    clear VALID_rs Hres0.
    clearbody st_src st_tgt tp_src tp_tgt.
    generalize smj_bot at 1 as f_s. generalize smj_bot as f_t.
    clear FIND mskctx bd.
    revert_until WF.
    gcofix CIH.
    intros rt rs st_s st_t tp_s tp_t f_t f_s.
    rewrite /helping_sim_inv.
    intros [tl [mtid [stid [ths [st_ctx [reqmap temp]]]]]].
    destruct temp as
      [-> [-> [-> [-> [Hreqmap [Hlookup [Hst1 [Hst2 Hres]]]]]]]].
    pose proof Hres as [Hrs Hr].

    destruct ((fst ∘ fst <$> tl) !! stid) as [i|] eqn:Htid; cycle 1.
    { giter_s. s. rewrite Htid. gstep_s. gcNormS. gstep_s. ss. }

    apply list_lookup_fmap_inv in Htid as
      [[[itr_src itr_tgt] no] [-> Htid]]; s.
    destruct no as [[phase [[rid st] roles]|helper]|].
    - eapply (helping_sim_owner mn msk jobs ctx WF r CIH); eauto.
    - eapply (helping_sim_helper mn msk jobs ctx WF r CIH); eauto.
    - eapply (helping_sim_ordinary mn msk jobs Hmsk ctx WF r CIH); eauto.
  Qed.
End HelpingOnOff.

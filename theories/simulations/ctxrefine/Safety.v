From CRIS.common Require Import Common ConcRA.
From CRIS.modules Require Import LMod Mod.
From CRIS.simulations.ctxrefine Require Import CtxRefine CtxRefineFacts.
From iris.proofmode Require Import proofmode.

Lemma improves_safe src tgt :
  Beh.improves src tgt -> Beh.safe src -> Beh.safe tgt.
Proof.
  intros INCL SAFE tr H. exact (SAFE tr (INCL tr H)).
Qed.

Definition safe_lmod {Σ} (M : LMod.t Σ) : Prop :=
  Beh.safe (Beh.of_itree (LMod.compile M tt↑)).

Lemma refines_lmod_safe {Σ} (Mt Ms : LMod.t Σ) :
  refines_lmod Mt Ms -> safe_lmod Ms -> safe_lmod Mt.
Proof. apply improves_safe. Qed.

Section Safety.
  Context `{!crisG Γ Σ α β τ _S _I}.

  (* The source resource is supplied by adequacy. The target starts at ε. *)
  Lemma refines_safe Mt Ms
      (WF : Mod.wf Mt)
      (SAFE : ∀ rs, ✓ rs -> safe_lmod (Mod.to_lmod Ms rs)) :
    winv (∅,∅) ∗ refines Mt Ms ⊢ ⌜safe_lmod (Mod.to_lmod Mt ε)⌝.
  Proof.
    iIntros "H".
    iDestruct (refines_adequacy Mt Ms WF with "H") as %(rs & VALID & REF).
    iPureIntro. eapply refines_lmod_safe; [exact REF | apply SAFE, VALID].
  Qed.
End Safety.

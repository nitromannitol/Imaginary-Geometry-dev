import IGBlueprint.Lib.N43_5FinTwD

/-!
# Node 43.5: the pieces of the kernel of one arm

`piece_right`: on a right landing the arm is its first arc. `piece_wrong`: on a wrong landing, for each of the two sizes, the arm is the
image of the whole arm of the twin. In both cases the kernel is carried back from the twin, and the arm and the record of the twin have
the same information.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N42_1Fin (RC)

variable {K : ℝ} {w : Word} {z : ℂ}

theorem enc_inj (x y : RC) (h : N42_1Fin.encR ((N42_1Fin.decR x).1, false) = N42_1Fin.encR ((N42_1Fin.decR y).1, false)) :
    (N42_1Fin.decR x).1 = (N42_1Fin.decR y).1 := by
  have h1 := congrArg N42_1Fin.decR h
  rw [N42_1Fin.decR_encR (r := ((N42_1Fin.decR x).1, false)) (N42_1Fin.decS_cont _),
    N42_1Fin.decR_encR (r := ((N42_1Fin.decR y).1, false)) (N42_1Fin.decS_cont _)] at h1
  exact (Prod.mk.inj h1).1

/-- A piece whose mean is a Poisson word off the arm. -/
def Good (K : ℝ) (w : Word) (z : ℂ) (s : Side) (G : HField → RayStd × RC) (S : Set HField) : Prop :=
  ∃ (d : HField → RayStd × RC) (A : HField → Set ℂ) (M : HField → HField),
    Piece (w.unsigned K).law (fun h => arm flip (inp K w z h) s) G S d A M ∧
    ∀ᵐ h ∂(w.unsigned K).law, h ∈ S → A h = off (arm flip (inp K w z h) s).path ∧ poissonPieces (dual K) (A h) (M h)

theorem piece_right (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side)
    {G : HField → RayStd × RC} (hG : ∀ᵐ h ∂(w.unsigned K).law, G h = mark (arm flip (inp K w z h) s)) :
    Good K w z s G {h | (inp K w z h).land s ∈ s.ray} := by
  obtain ⟨w', z', E, ρ, g, fr⟩ := fr_first hK hw hz s
  obtain ⟨M, g1, g2⟩ := first_kernel h25 h27 hK fr.ends fr.up
  have hc := mea_cod (w := w') hK fr.up
  obtain ⟨M₂, k1, k2⟩ := fr.tw.pull (cod K w' z') (fun h => off (inp K w' z' h).first) M hc.aemeasurable (fun h => ⟨isOpen_off _, sdiff_subset⟩) g1
  obtain ⟨r, τ, hs⟩ := fr.sym
  set ρ₀ : RC := N42_1Fin.encR (default, false)
  have hd : Measurable fun h => (cod K w' z' (E h), ρ₀) := (hc.comp fr.tw.meas).prodMk measurable_const
  have sig : readSigma (w.unsigned K).law (fun h => (cod K w' z' (E h), ρ₀)) = readSigma (w.unsigned K).law (cod K w' z' ∘ E) :=
    le_antisymm (N42_1Fin.readSigma_mono_of (f := fun y : RayStd => (y, ρ₀)) (measurable_id.prodMk measurable_const) (ae_of_all _ fun _ => rfl))
      (N42_1Fin.readSigma_mono_of (f := fun y : RayStd × RC => y.1) measurable_fst (ae_of_all _ fun _ => rfl))
  have dfst : Det (w.unsigned K).law univ (fun h => (cod K w' z' (E h), ρ₀)) fun h => cod K w' z' (E h) := Det.of_ae (Φ := Prod.fst) (ae_of_all _ fun _ _ => rfl)
  have dinit := dfst.trans (det_cod h25 h27 hK fr)
  refine ⟨fun h => (cod K w' z' (E h), ρ₀), _, M₂, ⟨hd, sig ▸ k1, (aem_land hK hz s).nullMeasurableSet_preimage (mea_ray s),
    (dinit.trans (det_right s)).exists_set, ((det_mark hK hz s hG).trans (det_right s)).exists_set, ?_, ?_⟩, ?_⟩
  · obtain ⟨a, a1, a2⟩ := dinit.trans (det_ray h25 h27 hK hw hz s)
    refine ⟨a, a1, fun h hh h' hh' b b' e => ?_⟩
    have e1 : (inp K w z h).incoming s = (inp K w z h').incoming s := a2 h hh h' hh' (mem_univ _) (mem_univ _) e
    have e2 : (inp K w z h).initial s = (inp K w z h').initial s := by unfold ArmInput.initial; rw [e1]; rfl
    have e3 : (inp K w z h).contactGap s = (inp K w z h').contactGap s := by unfold ArmInput.contactGap ArmInput.land; rw [e2]; rfl
    show arm flip (inp K w z h) s = arm flip (inp K w z h') s
    rw [Reg.arm_right b, Reg.arm_right b', e1, e2, e3]
  · obtain ⟨a, a1, a2⟩ := (det_mark hK hz s hG).trans (det_init h25 h27 hK fr)
    exact ⟨a, a1, fun h hh h' hh' b b' e => Prod.ext (a2 h hh h' hh' (mem_univ _) (mem_univ _) e) rfl⟩
  · filter_upwards [fr.first, ae_pull fr.tw.meas fr.tw.law g2] with h a1 a2 b
    refine ⟨?_, k2 h a2⟩
    rw [Reg.arm_right b, ← a1, fr.tw.off_map hs]

theorem piece_wrong (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (s : Side)
    {G : HField → RayStd × RC} (hG : ∀ᵐ h ∂(w.unsigned K).law, G h = mark (arm flip (inp K w z h) s)) (β : Prop) :
    Good K w z s G {h | (inp K w z h).land s ∉ s.ray ∧ (Lg (inp K w z h) s ↔ β)} := by
  obtain ⟨w', z', E, ρ, g, fr, hl⟩ := fr_launch hK hw hz s β
  obtain ⟨r, N, R, hC⟩ := core h25 h27 hK fr.ends fr.up
  have := prob_unsigned hK w'
  have hd' : Measurable fun h => (cod K w' z' h, r h) := R.fam.mc.prodMk R.fam.mr
  have g1 : GreenGiven (w'.unsigned K).law (readSigma (w'.unsigned K).law fun h => (cod K w' z' h, r h)) id N
      (fun h => H \ remP w' z' (cod K w' z' h, r h)) := R.sig ▸ R.kern.green
  obtain ⟨M₂, k1, k2⟩ := fr.tw.pull (fun h => (cod K w' z' h, r h)) (fun h => H \ remP w' z' (cod K w' z' h, r h)) N hd'.aemeasurable
    (fun h => ⟨QuantumZipper.isOpen_H.sdiff ((ChartChoice.isClosed_finiteTrace _).union (ChartChoice.isClosed_finiteTrace _)), sdiff_subset⟩) g1
  obtain ⟨ρ₁, τ₁, hs⟩ := fr.sym
  have hd : Measurable fun h => (cod K w' z' (E h), r (E h)) := hd'.comp fr.tw.meas
  set S := {h | (inp K w z h).land s ∉ s.ray ∧ (Lg (inp K w z h) s ↔ β)} with hS
  have dfst : Det (w.unsigned K).law univ (fun h => (cod K w' z' (E h), r (E h))) fun h => cod K w' z' (E h) :=
    Det.of_ae (Φ := Prod.fst) (ae_of_all _ fun _ _ => rfl)
  have dinit := dfst.trans (det_cod h25 h27 hK fr)
  -- the twin after a wrong landing
  have hall : ∀ᵐ h ∂(w.unsigned K).law, h ∈ S → (inp K w z h).land s ∈ s.opp.ray ∧
      (∃ r' τ', N43_3Fin.Launch (inp K w z h) s (inp K w' z' (E h)) g r' τ') ∧
      Second (inp K w' z' (E h)) (sat ∅) ∧ Core K w' z' (E h) (r (E h)) (N (E h)) := by
    filter_upwards [ae_regs h25 h27 hK hw hz, rays_ae hK hw hz, ae_second (positiveStep h25 (restartStep_of h25 (gapStep h27) Rst.valueStep)) hK hw hz (sat ∅),
      ae_pull fr.tw.meas fr.tw.law (ae_facts h25 h27 hK fr.ends fr.up), ae_pull fr.tw.meas fr.tw.law hC] with h a1 a2 a3 a4 a5 b
    obtain ⟨l1, l2⟩ := hl h b.2
    have c1 : (inp K w z h).land s ∈ s.opp.ray := (a1.side s).resolve_left b.1
    obtain ⟨r', τ', hL⟩ := exists_launch (a := inp K w z h) hw.1.1 a2 s
    have c2 := a1.launch_wrong hL a2 c1
    have c3 := a3 s c2
    rw [l1, l2] at hL
    rw [l1] at c2 c3
    exact ⟨c1, ⟨r', τ', hL⟩, c3, a5 (a4.wrong.2 c2)⟩
  refine ⟨fun h => (cod K w' z' (E h), r (E h)), _, M₂, ⟨hd, k1, ?_, (dinit.trans (det_side hK hw hz s β)).exists_set,
    ((det_mark hK hz s hG).trans (det_side hK hw hz s β)).exists_set, ?_, ?_⟩, ?_⟩
  · refine ((aem_land hK hz s).nullMeasurableSet_preimage (mea_ray s)).compl.inter ?_
    show NullMeasurableSet {h | Lg (inp K w z h) s ↔ β} _
    by_cases hβ : β
    · have e : {h | Lg (inp K w z h) s ↔ β} = {h | Lg (inp K w z h) s} := by ext h; exact iff_true_right hβ
      rw [e]; exact mea_lg hK hw hz s
    · have e : {h | Lg (inp K w z h) s ↔ β} = {h | Lg (inp K w z h) s}ᶜ := by ext h; exact iff_false_right hβ
      rw [e]; exact (mea_lg hK hw hz s).compl
  · obtain ⟨a, a1, a2⟩ := (dinit.trans (det_ray h25 h27 hK hw hz s)).prod dfst
    refine ⟨a ∩ {h | (h ∈ S → Core K w' z' (E h) (r (E h)) (N (E h))) ∧ Facts K w' z' (E h)}, ?_, fun h hh h' hh' b b' e => ?_⟩
    · filter_upwards [a1, hall, ae_pull fr.tw.meas fr.tw.law (ae_facts h25 h27 hK fr.ends fr.up)] with h x y v using ⟨x, fun u => (y u).2.2.2, v⟩
    · have e0 := a2 h hh.1 h' hh'.1 (mem_univ _) (mem_univ _) e
      have e1 : (inp K w z h).incoming s = (inp K w z h').incoming s := congrArg Prod.fst e0
      have e2 : cod K w' z' (E h) = cod K w' z' (E h') := congrArg Prod.fst e
      have e3 : r (E h) = r (E h') := congrArg Prod.snd e
      obtain ⟨l1, l2⟩ := hl h b.2
      obtain ⟨m1, m2⟩ := hl h' b'.2
      have e4 : (inp K w' z' (E h)).first = (inp K w' z' (E h')).first := by
        have p1 := hh.2.2.dec
        have p2 := hh'.2.2.dec
        rw [e2, p2] at p1
        exact congrArg (Ray.limitPath hWin z') p1.symm
      refine arm_congr rfl rfl rfl e1 (by rw [l1, m1]; rfl) (by rw [l1, m1]; rfl) (by rw [l1, m1]; exact e4) (by rw [l2, m2]) fun _ => ?_
      rw [l1, m1, ← (hh.2.1 b).second, ← (hh'.2.1 b').second, e3]
  · obtain ⟨a, a1, a2⟩ := (det_mark hK hz s hG).trans (det_init h25 h27 hK fr)
    refine ⟨a ∩ {h | (h ∈ S → Core K w' z' (E h) (r (E h)) (N (E h))) ∧ G h = mark (arm flip (inp K w z h) s)}, ?_, fun h hh h' hh' b b' e => ?_⟩
    · filter_upwards [a1, hall, hG] with h x y v using ⟨x, fun u => (y u).2.2.2, v⟩
    · have e1 : cod K w' z' (E h) = cod K w' z' (E h') := a2 h hh.1 h' hh'.1 (mem_univ _) (mem_univ _) e
      have key : ∀ x, x ∈ S → Core K w' z' (E x) (r (E x)) (N (E x)) → (mark (arm flip (inp K w z x) s)).2 = N42_1Fin.encR ((N42_1Fin.decR (r (E x))).1, false) := by
        intro x hx c
        rw [arm_eq hx.1, (hl x hx.2).1, c.second]; rfl
      have e2 := congrArg Prod.snd e
      rw [hh.2.2, hh'.2.2, key h b (hh.2.1 b), key h' b' (hh'.2.1 b')] at e2
      have e3 := enc_inj _ _ e2
      refine Prod.ext e1 ?_
      show r (E h) = r (E h')
      rw [(hh.2.1 b).full, (hh'.2.1 b').full, ← (hh.2.1 b).second, ← (hh'.2.1 b').second, e3, e1]
  · filter_upwards [hall] with h a b
    obtain ⟨c1, ⟨r', τ', hL⟩, c3, c4⟩ := a b
    obtain ⟨l1, l2⟩ := hl h b.2
    have e : ρ '' (H \ remP w' z' (cod K w' z' (E h), r (E h))) = off (arm flip (inp K w z h) s).path := by
      rw [Reg.path_wrong (E := ∅) (l1.symm ▸ l2.symm ▸ hL) c1 (l1.symm ▸ c3), l1, l2, c4.dom, ← fr.tw.off_map hs]; rfl
    refine ⟨e, k2 h ?_⟩
    rw [c4.dom]; exact c4.piece

end IGBlueprint.Lib.N43_5Fin

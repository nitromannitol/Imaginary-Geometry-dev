import IGBlueprint.Lib.N44_2FinRec
import IGBlueprint.Lib.N44_2FinPrt
import IGBlueprint.Lib.N44_2FinObs

/-!
# Node 44.2, step `EdgeStep`: the records of all seeds

`Cx`: the records of the seeds and a measurable event of full measure on which they are good. `Cx.tree`: the records form a tree of labels in the sense of
`Tree`. `Cx.rds`: the σ-algebras of the seeds in the sense of `Rds`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin IGBlueprint.Lib.N44_1Fin

/-- **The records of the seeds.** -/
structure Cx (K : ℝ) (w : Word) (e : ℝ) (G : HField → Curve) (z : SeedList) (W : ℕ → HField → Rc) (S : Set HField) : Prop where
  ne : e ≠ 0
  seeds : inHalf z
  meas : ∀ i, Measurable (W i)
  kern : ∀ i, Kern (w.field K) (W i) Rs (fun h => (W i h).2)
  good : MeasurableSet S
  full : w.field K Sᶜ = 0
  legs : ∀ h ∈ S, Legs z (fun s i => (W i h).arm s)
  fills : ∀ h ∈ S, Fills z (fun s i => (W i h).arm s) (G h)
  sta : ∀ h ∈ S, ∀ i, Sta K w ((W i h).arm .left) ((W i h).arm .right) (W i h).2

/-- The records of the seeds after `v`. -/
def Uo (z : SeedList) (k : ℕ) : Set Rc := {y | (y.arm .left, y.arm .right) ∈ Oo (z k)}

/-- The records of the seeds after the target. -/
def Qe (z : SeedList) (e : ℝ) : Set Rc := {y | ∀ n : ℕ, ∃ k, y ∈ Uo z k ∧ ‖z k - e‖ < 1 / ((n : ℝ) + 1)}

theorem meas_arms : Measurable fun y : Rc => (y.arm .left, y.arm .right) :=
  (N43_5Fin.measurable_path.comp (measurable_fst.comp measurable_fst)).prodMk (N43_5Fin.measurable_path.comp (measurable_snd.comp measurable_fst))

theorem meas_uo (z : SeedList) (k : ℕ) : MeasurableSet (Uo z k) := meas_arms (meas_oo _)

theorem meas_qe (z : SeedList) (e : ℝ) : MeasurableSet (Qe z e) := by
  have : Qe z e = ⋂ n : ℕ, ⋃ k, Uo z k ∩ {_y | ‖z k - e‖ < 1 / ((n : ℝ) + 1)} := by ext y; simp [Qe]
  rw [this]
  exact .iInter fun n => .iUnion fun k => (meas_uo z k).inter (.const _)

/-- The component of the target after the seed `i`. -/
def Vw (e : ℝ) (W : ℕ → HField → Rc) (S : Set HField) (i : ℕ) (h : HField) : Set ℂ := {v | h ∈ S ∧ v ∈ Vr ((W i h).arm .left) ((W i h).arm .right) e}

theorem vr_sub (l r : Curve) (e : ℝ) : Vr l r e ⊆ H := fun v hv => by
  have h : pt v ∈ activeRegion half (realPt e) (closure (opening l r)) := hv
  unfold activeRegion at h
  split_ifs at h
  exacts [h.elim, N6_6.mem_of_pt_mem_half h.1.1]

namespace Cx
variable {K : ℝ} {w : Word} {e : ℝ} {G : HField → Curve} {z : SeedList} {W : ℕ → HField → Rc} {S : Set HField} (c : Cx K w e G z W S)
include c

theorem ae_good : ∀ᵐ h ∂w.field K, h ∈ S := measure_eq_zero_iff_ae_notMem.1 c.full |>.mono fun _ h => not_not.1 h

theorem known (i : ℕ) : MeasurableSet[readSigma (w.field K) (W i)] S := by
  have h1 := N42_1Fin.readSigma_null (P := w.field K) (F := W i) _ c.good.compl c.full
  rw [← compl_compl S]; exact @MeasurableSet.compl _ _ (readSigma (w.field K) (W i)) h1

theorem uo_iff {h : HField} (hh : h ∈ S) (i k : ℕ) : W i h ∈ Uo z k ↔ vis (G h) z k < vis (G h) z i := by
  have hL := c.legs h hh
  have h1 : W i h ∈ Uo z k ↔ before z (fun s i => (W i h).arm s) k i := oo_iff (hL.trace_cl .left i) (hL.trace_cl .right i) (c.seeds.1.1 ⟨k, rfl⟩)
  rw [h1, ← (c.fills h hh).order]; rfl

theorem qe_iff {h : HField} (hh : h ∈ S) (i : ℕ) : W i h ∈ Qe z e ↔ realPt e ∈ Pa (G h) z i := by
  have hL := c.legs h hh
  rw [pa_eq (c.fills h hh) i, past_iff c.seeds (hL.trace_cl .left i) (hL.trace_cl .right i)]
  refine forall_congr' fun n => exists_congr fun k => and_congr_left fun _ => ?_
  exact oo_iff (hL.trace_cl .left i) (hL.trace_cl .right i) (c.seeds.1.1 ⟨k, rfl⟩)

theorem jq_iff {h : HField} (hh : h ∈ S) (i : ℕ) : i ∈ Jq (G h) z e ↔ W i h ∉ Qe z e := by
  rw [c.qe_iff hh]; exact e_off (c.fills h hh) c.ne

omit c in
theorem vw_eq {h : HField} (hh : h ∈ S) (i : ℕ) : Vw e W S i h = Vr ((W i h).arm .left) ((W i h).arm .right) e := by
  ext v; exact ⟨fun h => h.2, fun h => ⟨hh, h⟩⟩

theorem vw_empty {h : HField} (hh : h ∈ S) {i : ℕ} (hi : W i h ∈ Qe z e) : Vw e W S i h = ∅ := by
  rw [vw_eq hh]
  have h1 := (c.qe_iff hh i).1 hi
  rw [pa_eq (c.fills h hh) i] at h1
  ext v
  show pt v ∈ activeRegion half (realPt e) (closure (opening _ _)) ↔ _
  unfold activeRegion
  rw [ite_eq_left h1]; exact Iff.rfl

theorem vw_comp {h : HField} (hh : h ∈ S) {i : ℕ} (hi : W i h ∉ Qe z e) : IsComp (H \ Rs (W i h)) (Vw e W S i h) := by
  rw [vw_eq hh]
  exact vr_comp (c.fills h hh) fun h1 => hi ((c.qe_iff hh i).2 h1)

theorem part (i : ℕ) (C : Set ℂ) (hC : IsCompact C) : MeasurableSet[readSigma (w.field K) (W i)] {h | C ⊆ Vw e W S i h} := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp only [empty_subset, ofPred_true]; exact @MeasurableSet.univ _ (readSigma (w.field K) (W i))
  by_cases hCH : C ⊆ H
  · have h1 : {h | C ⊆ Vw e W S i h} = S ∩ W i ⁻¹' ((Qe z e)ᶜ ∩ {y | (y.arm .left, y.arm .right) ∈ Uc e C}) := by
      ext h
      have key : h ∈ S → W i h ∉ Qe z e → (C ⊆ Vw e W S i h ↔ ((W i h).arm .left, (W i h).arm .right) ∈ Uc e C) := fun hh hi => by
        have hL := c.legs h hh
        have hF := c.fills h hh
        have h0 : realPt e ∉ Pa (G h) z i := fun h1 => hi ((c.qe_iff hh i).2 h1)
        have hoff : ∀ s, realPt e ∉ ((W i h).arm s).trace := fun s h1 => h0 ((arm_past hL hF s i).1 h1)
        rw [vw_eq hh]
        refine uc_iff (by rw [← pa_eq hF i]; exact h0) (hoff _) (hoff _) (vr_comp hF h0) hC hCH
      constructor
      · intro hv
        have hh : h ∈ S := (hv hq).1
        have hi : W i h ∉ Qe z e := fun hi => by
          have := hv hq
          rw [c.vw_empty hh hi] at this; exact this
        exact ⟨hh, hi, (key hh hi).1 hv⟩
      · rintro ⟨hh, hi, h2⟩
        exact (key hh hi).2 h2
    rw [h1]
    exact @MeasurableSet.inter _ (readSigma (w.field K) (W i)) _ _ (c.known i) (read_pre (c.meas i) ((meas_qe z e).compl.inter (meas_arms (meas_uc e C))))
  · have h1 : {h | C ⊆ Vw e W S i h} = ∅ := eq_empty_of_forall_notMem fun h hv => hCH fun v hv' => vr_sub _ _ _ (hv hv').2
    rw [h1]; exact @MeasurableSet.empty _ (readSigma (w.field K) (W i))

theorem away {h : HField} (hh : h ∈ S) {i k : ℕ} (hk : W i h ∈ Uo z k) : Disjoint (Rs (W k h)) (Vw e W S i h) := by
  refine disjoint_left.2 fun v hv hv' => ?_
  have hL := c.legs h hh
  have hF := c.fills h hh
  have h1 := (c.uo_iff hh i k).1 hk
  rw [vw_eq hh] at hv'
  have h2 : pt v ∈ activeRegion half (realPt e) (closure (opening ((W i h).arm .left) ((W i h).arm .right))) := hv'
  have h3 : pt v ∈ Pa (G h) z k := by
    rcases hv with hv | hv
    · exact (arm_past hL hF .left k).1 hv
    · exact (arm_past hL hF .right k).1 hv
  have h4 : pt v ∈ Pa (G h) z i := image_mono (Icc_subset_Icc_right h1.le) h3
  rw [pa_eq hF i] at h4
  unfold activeRegion at h2
  split_ifs at h2
  exacts [h2, h2.1.2 h4]

/-- **The records are a tree of labels.** -/
theorem tree : Tree (w.field K) (w.mean K) W Rs (fun i h => (W i h).2) (Uo z) (Vw e W S) where
  mean := mean_word K w
  gff := N11_1FinCap.gff_field w K
  meas := c.meas
  kern := c.kern
  order := meas_uo z
  part := c.part
  sub i h := fun v hv => vr_sub _ _ _ hv.2
  comp i := c.ae_good.mono fun h hh ⟨v, hv⟩ => c.vw_comp hh fun hi => by rw [c.vw_empty hh hi] at hv; exact hv
  away i k := c.ae_good.mono fun h hh hk _ => c.away hh hk

/-- **What the σ-algebras of the seeds know.** -/
theorem rds (y₀ : Rc) : Rds (w.field K) (fun i => readSigma (w.field K) (Qr W (Uo z) y₀ i)) (fun i h => {k | W i h ∈ Uo z k}) where
  le i := N30_2Ker.readSigma_le _
  null i s hs h0 := N42_1Fin.readSigma_null s hs h0
  ord i := by
    refine (@measurable_set_iff _ _ (readSigma (w.field K) (Qr W (Uo z) y₀ i)) _).2 fun k => ?_
    exact (@measurableSet_setOfPred _ (readSigma (w.field K) (Qr W (Uo z) y₀ i)) _).1 (own_le i _ (read_pre (c.meas i) (meas_uo z k)))
  nest i j A hA := by
    have hQ := fun i => measurable_qr (y₀ := y₀) c.meas (meas_uo z) i
    obtain ⟨hAm, _, ⟨B, hB, rfl⟩, h1⟩ := N42_1Fin.mem_readSigma.1 hA
    classical
    set Θ : (ℕ → Rc) → ℕ → Rc := fun q n => n.rec (q (i + 1)) fun k _ => if q (i + 1) ∈ Uo z k then q (k + 1) else y₀ with hΘ
    have hΘm : Measurable Θ := measurable_pi_iff.2 fun n => by
      cases n with
      | zero => exact measurable_pi_apply (i + 1)
      | succ k => exact Measurable.ite (measurable_pi_apply (i + 1) (meas_uo z k)) (measurable_pi_apply (k + 1)) measurable_const
    refine N42_1Fin.mem_readSigma.2 ⟨hAm.inter (c.meas j (meas_uo z i)), Qr W (Uo z) y₀ j ⁻¹' (Θ ⁻¹' B ∩ {q | q 0 ∈ Uo z i}),
      ⟨_, (hΘm hB).inter (measurable_pi_apply 0 (meas_uo z i)), rfl⟩, ?_⟩
    filter_upwards [h1, c.ae_good] with h h2 hh
    have h3 : W j h ∈ Uo z i → Θ (Qr W (Uo z) y₀ j h) = Qr W (Uo z) y₀ i h := fun hij => by
      have e1 : Qr W (Uo z) y₀ j h (i + 1) = W i h := ite_eq_left hij
      funext n
      cases n with
      | zero => exact e1
      | succ k =>
        show (if Qr W (Uo z) y₀ j h (i + 1) ∈ Uo z k then Qr W (Uo z) y₀ j h (k + 1) else y₀) = if W i h ∈ Uo z k then W k h else y₀
        rw [e1]
        by_cases hk : W i h ∈ Uo z k
        · have hjk : W j h ∈ Uo z k := (c.uo_iff hh j k).2 (((c.uo_iff hh i k).1 hk).trans ((c.uo_iff hh j i).1 hij))
          rw [ite_eq_left hk, ite_eq_left hk]; exact ite_eq_left hjk
        · rw [ite_eq_right hk, ite_eq_right hk]
    constructor
    · rintro ⟨h4, h5⟩
      exact ⟨by show Θ _ ∈ B; rw [h3 h5]; exact h2.1 h4, h5⟩
    · rintro ⟨h4, h5⟩
      have h6 : Θ (Qr W (Uo z) y₀ j h) ∈ B := h4
      rw [h3 h5] at h6
      exact ⟨h2.2 h6, h5⟩

end Cx

end IGBlueprint.Lib.N44_2Fin

import IGBlueprint.Lib.N44_2FinEdg

/-!
# Node 44.2, step `EdgeStep`: the values of the means at the seeds

`vals_of`: the values `Vals` in the frame of a seed before the target. On an interval of the line which goes to an arm, the arm runs on the first arc of an
earlier seed (`cover_chart`); there the mean has the boundary value of the mean of this first arc (`Lnk`), which is known (`arc_lim`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin IGBlueprint.Lib.N44_1Fin
open IGBlueprint.Lib.N29_8Fin (Fi)

variable {K : ℝ} {w : Word} {e : ℝ} {G : HField → Curve} {z : SeedList} {W : ℕ → HField → Rc} {S : Set HField}

/-- On the part `V` the means `M` and `T` have the same boundary values where the chart runs on the curve `f`. -/
def Lnk (V : Set ℂ) (f : Curve) (M T : HField) : Prop := ∀ (X : HalfPath) (t : ℝ≥0) (e : ℝ), X.valid → e ≠ 0 → Ve X t e = V → ∀ u : ℝ,
  (∀ᶠ y : ℝ in 𝓝 u, Fi X t y ≠ -e ∧ pt (Fe X t e y) ∈ f.trace) → Tendsto (fun v => hvalue M (Fe X t e v) - hvalue T (Fe X t e v)) (𝓝[H] (u : ℂ)) (𝓝 0)

/-- The part of the seed `i` when `d` is before `i`. -/
def Vd (e : ℝ) (W : ℕ → HField → Rc) (S : Set HField) (z : SeedList) (i d : ℕ) (h : HField) : Set ℂ := {v | v ∈ Vw e W S i h ∧ W i h ∈ Uo z d}

/-- **The values of the mean at a seed before the target.** -/
theorem vals_of (c : Cx K w e G z W S) {h : HField} (hh : h ∈ S) {f : Side → ℕ → Curve} {T : Side → ℕ → HField}
    (hst : ∀ s d, Stem (f s d) ((W d h).arm s)) (hav : ∀ s d, ArcVal K s (z d) ((W d h).arm .left) ((W d h).arm .right) (f s d) (T s d))
    (hlk : ∀ i d s, Lnk (Vd e W S z i d h) (f s d) (W i h).2 (T s d)) {i : ℕ} (hi : i ∈ Jq (G h) z e) :
    Vals K w (hz (G h) z e) (te z e W i h) e ((W i h).arm .left) ((W i h).arm .right) (W i h).2 := by
  obtain ⟨⟨p, p', F⟩, hV, -⟩ := c.frame hh hi
  obtain ⟨a1, a2, a3, a4⟩ := c.sta h hh i
  refine ⟨a1, a2, a3, a4, fun s α β hαβ hy => ?_⟩
  have hL := c.legs h hh
  have hF := c.fills h hh
  set X := hz (G h) z e
  set t := te z e W i h
  have harm : (Frame.armS s ((W i h).arm .left) ((W i h).arm .right)) = (W i h).arm s := by cases s <;> rfl
  rw [harm] at hy
  obtain ⟨u, hu, d, hd, hev⟩ := cover_chart hL hF hst s i (F := Fe X t e) (α := α) (β := β)
    (fun y hy' => (F.contAt (hy y hy').1).1.continuousWithinAt) hαβ (F.ne_const hαβ fun y hy' => (hy y hy').1) fun y hy' => (hy y hy').2
  refine ⟨u, hu, ?_⟩
  have hev1 : ∀ᶠ y : ℝ in 𝓝 u, Fi X t y ≠ -e ∧ pt (Fe X t e y) ∈ (f s d).trace ∧ pt (Fe X t e y) ∈ half := by
    filter_upwards [hev, isOpen_Ioo.mem_nhds hu] with y h1 h2 using ⟨(hy y h2).1, h1⟩
  have hbef : W i h ∈ Uo z d := (c.uo_iff hh i d).2 hd
  have hdj : d ∈ Jq (G h) z e := hd.trans hi
  have hoff := (e_off hF c.ne).1 hdj
  have hoffA : ∀ s, realPt e ∉ ((W d h).arm s).trace := fun s h1 => hoff ((arm_past hL hF s d).1 h1)
  obtain ⟨q, q', hq, hq', e1, e2⟩ := ray_side hL d
  have hVd : Ve X t e = Vd e W S z i d h := by
    rw [hV]; ext v; exact ⟨fun h1 => ⟨h1, hbef⟩, fun h1 => h1.1⟩
  have hsub : Ve X t e ⊆ off2 ((W d h).arm .left) ((W d h).arm .right) := fun v hv => by
    rw [hV] at hv
    exact ⟨vr_sub _ _ _ hv.2, fun h1 => disjoint_left.1 (c.away hh hbef) h1 hv⟩
  have hid : i ≠ d := fun h1 => by rw [h1] at hd; exact lt_irrefl _ hd
  have hne : Fe X t e u ≠ z d := fun h1 => by
    have h2 : pt (z d) ∈ ((W i h).arm s).trace := h1 ▸ (hy u hu).2.2
    have h3 : pt (z d) ∈ ((W d h).arm s.opp).trace := by rw [← hL.start s.opp d]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h4 := hL.cross s i d
    rw [ite_eq_right hid] at h4
    have h5 : pt (z d) ∈ ((W i h).arm s).trace ∩ ((W d h).arm s.opp).trace := ⟨h2, h3⟩
    rw [h4] at h5; exact h5
  have hout : e < q ∨ q' < e := by
    by_contra hn
    push Not at hn
    have h0 : e ≠ q := fun h1 => hoffA .left (by rw [h1, ← e1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    have h0' : e ≠ q' := fun h1 => hoffA .right (by rw [h1, ← e2]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    refine hoff ?_
    rw [pa_eq hF d]
    exact feet_in hL d e1 e2 hq hq' ⟨lt_of_le_of_ne hn.1 h0.symm, lt_of_le_of_ne hn.2 h0'⟩ (hoffA _) (hoffA _)
  have h1 := arc_lim F.va c.ne e1 e2 hout (hoffA _) (hoffA _) hsub hev1 hne (hav s d)
  have h2 := (hlk i d s X t e F.va c.ne hVd u (hev1.mono fun y h => ⟨h.1, h.2.1⟩)).add h1
  rw [zero_add] at h2
  refine h2.congr fun v => ?_
  unfold word; ring

/-- The kernels of the first arcs give the links. -/
theorem lnk_ae (c : Cx K w e G z W S) {F₀ : HField → N28_2Fin.RayStd × Curve} {T₀ : HField → HField} (k₀ : Kern (w.field K) F₀ rm T₀) {s : Side} {d : ℕ}
    (hst : ∀ᵐ h ∂w.field K, Stem (F₀ h).2 ((W d h).arm s)) (i : ℕ) : ∀ᵐ h ∂w.field K, Lnk (Vd e W S z i d h) (F₀ h).2 (W i h).2 (T₀ h) := by
  refine ae_link (mean_word K w) (N11_1FinCap.gff_field w K) (c.kern i) k₀ (hst.mono fun h ⟨_, _, τ, _, _, h1, _, h2⟩ => h1 ▸ h2) (V := Vd e W S z i d) (fun C hC => ?_)
    (fun h v hv => vr_sub _ _ _ hv.1.2) (c.ae_good.mono fun h hh ⟨v, hv⟩ => ?_) ?_
  · rcases C.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · simp only [empty_subset, ofPred_true]; exact @MeasurableSet.univ _ (readSigma (w.field K) (W i))
    · have h1 : {h | C ⊆ Vd e W S z i d h} = {h | C ⊆ Vw e W S i h} ∩ W i ⁻¹' Uo z d := by
        ext h; exact ⟨fun hx => ⟨fun v hv => (hx hv).1, (hx hq).2⟩, fun hx v hv => ⟨hx.1 hv, hx.2⟩⟩
      rw [h1]; exact @MeasurableSet.inter _ (readSigma (w.field K) (W i)) _ _ (c.part i C hC) (read_pre (c.meas i) (meas_uo z d))
  · have h1 : Vd e W S z i d h = Vw e W S i h := by ext u; exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hv.2⟩⟩
    rw [h1]
    exact c.vw_comp hh fun hi => by have := hv.1; rw [c.vw_empty hh hi] at this; exact this
  · filter_upwards [c.ae_good, hst] with h hh h1 ⟨v, hv⟩
    refine disjoint_left.2 fun x hx hx' => disjoint_left.1 (c.away hh hv.2) ?_ hx'.1
    have h2 : pt x ∈ ((W d h).arm s).trace := h1.sub hx
    cases s
    exacts [.inl h2, .inr h2]

end IGBlueprint.Lib.N44_2Fin

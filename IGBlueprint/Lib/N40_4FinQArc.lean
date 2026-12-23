import IGBlueprint.Lib.N42_4FinSnc
import IGBlueprint.Lib.N26_1FinRead

/-!
# Node 40.4: the trace of a line determines the ray

`arc_det`: two lines with the same image of a first part have the same rays up to the same time. `past_det`: then the pasts of the rays,
in the sense of the stops of a plan, agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (pk lineArc lineArc_mid lineArc_zero lineArc_injOn lineArc_continuousOn)
open IGBlueprint.Lib.N42_4Fin (core ck ck_mem lt_ck ck_arc ck_of ck_lt)
open IGBlueprint.Lib.N22_1Fin (Good SamePast)

variable {f f' : ℝ → ℂ} {e e' : PlaneRay} {x x' : ℝ}

theorem ck_le {t x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ck t ≤ x ↔ t ≤ N29_5Fin.lt x := by
  have h := ck_lt.2.le_iff_le (a := t) (b := N29_5Fin.lt x)
  rwa [ck_of hx] at h

theorem trace_sub (hf : ProperLine f) (h1 : ∀ t, Complex.exp (f t) = e.η t) (h2 : ∀ t, Complex.exp (f' t) = e'.η t)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx' : x' ∈ Ioo (0 : ℝ) 1) (h : lineArc f '' Icc 0 x ⊆ lineArc f' '' Icc 0 x') :
    e.trace (N29_5Fin.lt x) ⊆ e'.trace (N29_5Fin.lt x') := by
  rintro z (rfl | ⟨t, ht, rfl⟩)
  · exact mem_insert _ _
  · have hc := ck_mem t
    obtain ⟨V, hV, he⟩ := h ⟨ck t, ⟨hc.1.le, (ck_le hx).2 ht⟩, rfl⟩
    have hV0 : 0 < V := by
      refine lt_of_le_of_ne hV.1 fun h0 => ?_
      rw [← h0, lineArc_zero, ← lineArc_zero (f := f)] at he
      exact hc.1.ne (lineArc_injOn hf ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hc) he)
    have hV1 : V ∈ Ioo (0 : ℝ) 1 := ⟨hV0, hV.2.trans_lt hx'.2⟩
    rw [ck_arc, lineArc_mid hV1] at he
    refine mem_insert_of_mem _ ⟨N29_5Fin.lt V, N29_5Fin.lt_strictMono.monotoneOn hV1 hx' hV.2, ?_⟩
    rw [← h2, N29_5Fin.pk_injective he, h1]

/-- **The image of a first part of the line determines the ray.** -/
theorem arc_det (hf : ProperLine f) (hf' : ProperLine f') (h1 : ∀ t, Complex.exp (f t) = e.η t) (h2 : ∀ t, Complex.exp (f' t) = e'.η t)
    (hg : e.generated) (hg' : e'.generated) (hx : x ∈ Ioo (0 : ℝ) 1) (hx' : x' ∈ Ioo (0 : ℝ) 1)
    (h : lineArc f '' Icc 0 x = lineArc f' '' Icc 0 x') : x = x' ∧ EqOn e.η e'.η (Iic (N29_5Fin.lt x)) := by
  have key : ∀ {y y' : ℝ}, y ∈ Ioo (0 : ℝ) 1 → y' ∈ Ioo (0 : ℝ) 1 → lineArc f '' Icc 0 y = lineArc f' '' Icc 0 y' → y = y' := by
    intro y y' hy hy' h
    have h3 := (trace_sub hf h1 h2 hy hy' h.subset).antisymm (trace_sub hf' h2 h1 hy' hy h.symm.subset)
    exact N29_5Fin.lt_strictMono.injOn hy hy' (N26_1Fin.time_of_trace (hg _) (hg' _) le_rfl le_rfl h3)
  refine ⟨key hx hx' h, ?_⟩
  have hc : ∀ {f : ℝ → ℂ} {x : ℝ}, ProperLine f → x ∈ Ioo (0 : ℝ) 1 → ContinuousOn (fun V => pt (lineArc f V)) (Icc 0 x) := fun hf hx =>
    OnePoint.continuous_coe.comp_continuousOn ((lineArc_continuousOn hf).mono (Icc_subset_Icc_right hx.2.le))
  have hi : ∀ {f : ℝ → ℂ} {x : ℝ}, ProperLine f → x ∈ Ioo (0 : ℝ) 1 → InjOn (fun V => pt (lineArc f V)) (Icc 0 x) :=
    fun hf hx a ha b hb he => lineArc_injOn hf (Icc_subset_Icc_right hx.2.le ha) (Icc_subset_Icc_right hx.2.le hb) (OnePoint.coe_injective he)
  have h0 : lineArc f 0 = lineArc f' 0 := by rw [lineArc_zero, lineArc_zero]
  obtain ⟨ρ, -, -, a3, -, a5⟩ := core (Γ := fun V => pt (lineArc f' V)) (S := 0) (S' := x') (s₀ := 0) (hc hf' hx') (hi hf' hx')
    ⟨le_rfl, hx'.1.le⟩ (X := fun V => pt (lineArc f V)) (T := x) hx.1.le (hc hf hx) (fun r hr => by
      obtain ⟨V, hV, he⟩ := h.subset ⟨r, hr, rfl⟩
      exact ⟨V, hV, congrArg pt he⟩) (G := Ioi 0) (fun r₁ r₂ h1 h2 _ => by
        obtain ⟨r, hr⟩ := exists_between h2
        exact ⟨r, hr, h1.trans_lt hr.1⟩)
    (fun r _ hr r' hr' hne he => hne (hi hf hx hr' hr he)) (fun r hr0 hr => by
      rintro ⟨V, hV, he⟩
      have hV0 : V = 0 := le_antisymm hV.2 hV.1
      have h3 : lineArc f r = lineArc f 0 := by rw [h0, ← hV0]; exact (OnePoint.coe_injective he).symm
      exact (show (0:ℝ) < r from hr0).ne' (lineArc_injOn hf (Icc_subset_Icc_right hx.2.le hr) ⟨le_rfl, zero_le_one⟩ h3))
    ⟨0, ⟨le_rfl, le_rfl⟩, by show pt (lineArc f' 0) = pt (lineArc f 0); rw [h0]⟩
  intro t ht
  have hc := ck_mem t
  have hcx : ck t ≤ x := (ck_le hx).2 ht
  obtain ⟨b1, b2⟩ := a5 (ck t) ⟨hc.1, hcx⟩
  obtain ⟨b3, b4⟩ := a3 (ck t) ⟨hc.1.le, hcx⟩
  have b5 : ρ (ck t) ∈ Ioo (0 : ℝ) 1 := ⟨b1, b3.2.trans_lt hx'.2⟩
  have b6 : lineArc f '' Icc 0 (ck t) = lineArc f' '' Icc 0 (ρ (ck t)) := by
    refine OnePoint.coe_injective.image_injective ?_
    rw [image_image, image_image]
    refine Eq.trans ?_ b2
    refine (union_eq_self_of_subset_left ?_).symm
    rintro _ ⟨V, hV, rfl⟩
    have hV0 : V = 0 := le_antisymm hV.2 hV.1
    exact ⟨0, ⟨le_rfl, hc.1.le⟩, by show pt (lineArc f 0) = pt (lineArc f' V); rw [hV0, h0]⟩
  have b7 := key hc b5 b6
  rw [← b7] at b4
  have b8 : lineArc f' (ck t) = lineArc f (ck t) := OnePoint.coe_injective b4
  rw [ck_arc, ck_arc] at b8
  rw [← h1, ← h2, N29_5Fin.pk_injective b8]

/-- **The pasts for the stops.** -/
theorem past_det (hg : e ∈ Good) (hg' : e' ∈ Good) (h : e.generated) (h' : e'.generated) {T : ℝ} (hp : e.passiveTo T) (hp' : e'.passiveTo T)
    (hη : EqOn e.η e'.η (Iic T)) {t : ℝ} (ht : t ≤ T) : e.past t = e'.past t := by
  obtain ⟨-, n, hn⟩ := N26_1Fin.past_unique hg hg' (h T) (h' T) hp hp' (N26_1Fin.prefix_congr (h T) hη).symm
  funext s
  have hs : min s t ≤ T := (min_le_right _ _).trans ht
  refine Prod.ext ?_ (Prod.ext (hn.X hs) (hη hs))
  show cis (e.U (min s t)) = cis (e'.U (min s t))
  rw [← hn.U hs]
  exact (N26_1Fin.cis_add_turns _ _).symm

end IGBlueprint.Lib.N40_4Fin

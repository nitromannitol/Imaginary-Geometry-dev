import IGBlueprint.Lib.N48_4FinScl
import IGBlueprint.Lib.N40_4FinPrt

/-!
# Node 42.4: a code for the lenses between two lines

As in node 29.8, a lens is coded by its map, the argument of the derivative, and here by the two lines and the times of its two ends,
so that all conditions are Borel and fix the lens. `Chart2`: the map is a conformal map onto a component of the complement of the two
lines. `Ends2`: the map goes to the two ends along the imaginary axis. `code_eq`: these conditions fix the map of the scaled lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace Metric
open scoped Real
open QuantumZipper.CA (realMobius)
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open IGBlueprint.Lib.N29_7Fin (LiftOK exists_walls H_sub)
open IGBlueprint.Lib.N29_8Plane (Hs isOpen_Hp ext0 ext0_eq ext0_image ext0_cont range_conn up_of_conn line_far exists_mob mob_dil I_mem)

/-- `F` maps the half-plane conformally onto the component of the point `n` off the two lines, and the first point `j` of `planeList` in
the projection is the image of a point of norm one. -/
structure Chart2 (n j : ℕ) (L M : ℝ → ℂ) (F : C(Hs, ℂ)) : Prop where
  diff : DifferentiableOn ℂ (ext0 F) H
  inj : ∀ z w : Hs, z ≠ w → Complex.exp (F z) ≠ Complex.exp (F w)
  off : ∀ (z : Hs) (t : ℝ), F z ≠ L t ∧ F z ≠ M t
  prop : ∀ R m : ℕ, ∃ N : ℕ, ∀ i : ℕ, denseSeq Hs i ∈ CompactExhaustion.choice Hs N ∨ (R : ℝ) ≤ ‖F (denseSeq Hs i)‖ ∨
    ∃ t : ℚ, ‖F (denseSeq Hs i) - L t‖ < 1 / ((m : ℝ) + 1) ∨ ‖F (denseSeq Hs i) - M t‖ < 1 / ((m : ℝ) + 1)
  base : ∃ z : Hs, F z = denseSeq ℂ n
  first : ∀ i < j, ∀ z : Hs, Complex.exp (F z) ≠ planeList i
  scale : ∃ z : Hs, ‖z.1‖ = 1 ∧ Complex.exp (F z) = planeList j

/-- The points of the imaginary axis near zero and near infinity. -/
def dn (m : ℕ) : Hs := ⟨((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I, by
  show 0 < (((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
  rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity⟩
def fr (m : ℕ) : Hs := ⟨(((m : ℝ) + 1 : ℝ) : ℂ) * Complex.I, by
  show 0 < ((((m : ℝ) + 1 : ℝ) : ℂ) * Complex.I).im
  rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; positivity⟩

/-- The two ends of the lens: contacts of the two lines, in their order. -/
structure Ends2 (L M : ℝ → ℂ) (F : C(Hs, ℂ)) (e : (ℝ × ℝ) × (ℝ × ℝ)) : Prop where
  s0 : 0 ≤ e.1.1
  slt : e.1.1 < e.1.2
  s1 : e.1.2 ≤ 1
  t0 : e.2.1 ∈ Icc (0 : ℝ) 1
  t1 : e.2.2 ∈ Icc (0 : ℝ) 1
  opening : lineArc L e.1.1 = lineArc M e.2.1
  closing : lineArc L e.1.2 = lineArc M e.2.2
  low : Tendsto (fun m => pk (F (dn m))) atTop (𝓝 (lineArc L e.1.1))
  high : Tendsto (fun m => pk (F (fr m))) atTop (𝓝 (lineArc L e.1.2))

variable {n j : ℕ} {L M : ℝ → ℂ} {F : C(Hs, ℂ)} {l : Lens} {a c : Passage}

theorem Chart2.injOn (h : Chart2 n j L M F) : InjOn (ext0 F) H := fun z hz w hw he => by
  by_contra hne
  refine h.inj ⟨z, hz⟩ ⟨w, hw⟩ (fun h1 => hne (congrArg Subtype.val h1)) ?_
  rw [ext0_eq _ hz, ext0_eq _ hw] at he
  exact congrArg Complex.exp he

theorem Chart2.open (h : Chart2 n j L M F) : IsOpen (range F) := by
  rw [← ext0_image]; exact N24_3Fin.isOpen_image isOpen_Hp h.diff h.injOn

/-- **The image of `F` is closed in the complement of the two lines.** -/
theorem Chart2.closed (h : Chart2 n j L M F) {w : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hw : ∀ t, ε ≤ ‖w - L t‖ ∧ ε ≤ ‖w - M t‖) (hc : w ∈ closure (range F)) : w ∈ range F := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨R, hR⟩ := exists_nat_gt (‖w‖ + 1)
  obtain ⟨N, hN⟩ := h.prop R m
  have hK : IsCompact (F '' (CompactExhaustion.choice Hs N)) :=
    ((CompactExhaustion.choice Hs).isCompact N).image F.continuous
  by_contra hcon
  have hw' : w ∉ F '' (CompactExhaustion.choice Hs N) := fun ⟨z, _, hz⟩ => hcon ⟨z, hz⟩
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl w hw'
  set s := min r (min 1 (1 / ((m : ℝ) + 1))) with hs
  have hs0 : 0 < s := lt_min hr (lt_min one_pos (by positivity))
  have hd : Dense (range (denseSeq Hs)) := denseRange_denseSeq Hs
  have hcl : w ∈ closure (F '' range (denseSeq Hs)) := by
    have h1 : range F ⊆ closure (F '' range (denseSeq Hs)) := by
      rw [← image_univ, ← hd.closure_eq]; exact image_closure_subset_closure_image F.continuous
    exact closure_minimal h1 isClosed_closure hc
  obtain ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hi⟩ := Metric.mem_closure_iff.1 hcl s hs0
  rw [dist_eq_norm] at hi
  have h1 : s ≤ r := min_le_left _ _
  have h2 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : s ≤ 1 / ((m : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  rcases hN i with h4 | h4 | ⟨t, h4 | h4⟩
  · have h5 : F (denseSeq Hs i) ∈ ball w r := by rw [mem_ball, dist_comm, dist_eq_norm]; linarith
    exact hrK h5 ⟨_, h4, rfl⟩
  · have h5 := norm_sub_norm_le (F (denseSeq Hs i)) w
    rw [norm_sub_rev] at h5; linarith
  · have h5 := (hw t).1
    have h6 := norm_add_le (w - F (denseSeq Hs i)) (F (denseSeq Hs i) - L t)
    rw [sub_add_sub_cancel] at h6; linarith
  · have h5 := (hw t).2
    have h6 := norm_add_le (w - F (denseSeq Hs i)) (F (denseSeq Hs i) - M t)
    rw [sub_add_sub_cancel] at h6; linarith

theorem dom_gap (hl : l.incident a c) : points l.dom ⊆ Gap a.pos c.pos := by
  obtain ⟨z, -, e⟩ := hl.2.1
  rw [e]; exact connectedComponentIn_subset _ _

theorem gap_off (ha : ProperLine a.pos) (hc : ProperLine c.pos) {w : ℂ} (hw : w ∈ Gap a.pos c.pos) (t : ℝ) : w ≠ a.pos t ∧ w ≠ c.pos t :=
  ⟨fun h => (range_notMem_sides ha t).1 (h ▸ hw.1), fun h => (range_notMem_sides hc t).2 (h ▸ hw.2)⟩

theorem image2 (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hl : l.incident a c) (h : Chart2 n j a.pos c.pos F)
    (hn : denseSeq ℂ n ∈ points l.dom) : range F = points l.dom := by
  have hsub := dom_gap hl
  obtain ⟨x, hx, hU⟩ := hl.2.1
  have hn' : denseSeq ℂ n ∈ range F := h.base
  have ho1 : range F ⊆ (range a.pos)ᶜ := by
    rintro _ ⟨z, rfl⟩ ⟨t, ht⟩; exact (h.off z t).1 ht.symm
  have ho2 : range F ⊆ (range c.pos)ᶜ := by
    rintro _ ⟨z, rfl⟩ ⟨t, ht⟩; exact (h.off z t).2 ht.symm
  refine Subset.antisymm ?_ ?_
  · have h1 : range F ⊆ Gap a.pos c.pos := fun v hv =>
      ⟨(up_of_conn (range_conn F) ho1 hn').1 (hsub hn).1 hv, (up_of_conn (range_conn F) ho2 hn').2 (hsub hn).2 hv⟩
    rw [hU] at hn ⊢
    rw [connectedComponentIn_eq hn]
    exact (range_conn F).subset_connectedComponentIn hn' h1
  · have hcon : IsPreconnected (points l.dom) := by rw [hU]; exact isPreconnected_connectedComponentIn
    refine hcon.subset_of_closure_inter_subset h.open ⟨_, hn, hn'⟩ ?_
    rintro w ⟨hw, hwd⟩
    have hg := gap_off ha hc (hsub hwd)
    obtain ⟨ε₁, he1, h1⟩ := line_far ha (w := w) (fun ⟨t, ht⟩ => (hg t).1 ht.symm)
    obtain ⟨ε₂, he2, h2⟩ := line_far hc (w := w) (fun ⟨t, ht⟩ => (hg t).2 ht.symm)
    exact h.closed (lt_min he1 he2) (fun t => ⟨(min_le_left _ _).trans (h1 t), (min_le_right _ _).trans (h2 t)⟩) hw

/-- A common point of the two lines in the closed lens is one of the two ends. -/
theorem ends_only (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hac : Below a.pos c.pos) {s₀ s₁ t₀ t₁ : ℝ}
    (h : Cell a.pos c.pos s₀ s₁ t₀ t₁) (hroom : l.room = pt '' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (he : lineArc a.pos s = lineArc c.pos t)
    (hp : pt (lineArc a.pos s) ∈ closure l.room) : s = s₀ ∨ s = s₁ := by
  rw [hroom, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan ha hc))] at hp
  obtain ⟨w, hw, hwe⟩ := hp
  rw [show w = lineArc a.pos s from OnePoint.coe_injective hwe] at hw
  have hsI := h.mem_times ha ha hc (N29_5Fin.Below.refl _) hac h.s0I h.s1I h.slt rfl rfl hs hw
  rcases hsI.1.eq_or_lt with h1 | h1
  · exact Or.inl h1.symm
  rcases hsI.2.eq_or_lt with h2 | h2
  · exact Or.inr h2
  · exact absurd he (h.free s ⟨h1, h2⟩ t ht)

theorem dn_lim : Tendsto (fun m => (dn m : ℂ)) atTop (𝓝 0) := by
  have h3 : Tendsto (fun m : ℕ => (((1 / ((m : ℝ) + 1) : ℝ)) : ℂ) * Complex.I) atTop (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
  rwa [Complex.ofReal_zero, zero_mul] at h3

theorem fr_lim : Tendsto (fun m => ‖(fr m : ℂ)‖) atTop atTop := by
  have e : (fun m => ‖(fr m : ℂ)‖) = fun m : ℕ => (m : ℝ) + 1 := funext fun m => by
    show ‖(((m : ℝ) + 1 : ℝ) : ℂ) * Complex.I‖ = _
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [e]
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem half_cl {z : ℂ} (hz : z ∈ H) : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩

/-- **The conditions fix the map of a scaled lens.** -/
theorem code_eq (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hac : Below a.pos c.pos) (hG : InjOn Complex.exp (a.gapRegion c))
    (hl : l.incident a c) (hs : l.scaled) (hn : denseSeq ℂ n ∈ points l.dom) (hj : sInf {i | planeList i ∈ l.physical} = j)
    (hF : Chart2 n j a.pos c.pos F) {e : (ℝ × ℝ) × (ℝ × ℝ)} (hE : Ends2 a.pos c.pos F e) :
    ∀ z ∈ H, ext0 F z = l.liftMap z := by
  have hV := image2 ha hc hl hF hn
  obtain ⟨hL, -⟩ := exists_walls ha hc hl.1 hl.2.2
  have hv := hl.1
  have hFb : BijOn (ext0 F) H (points l.dom) := by
    refine ⟨fun z hz => ?_, hF.injOn, fun w hw => ?_⟩
    · rw [← hV, ← ext0_image]; exact mem_image_of_mem _ hz
    · rw [← hV, ← ext0_image] at hw; exact hw
  have hlb : BijOn l.liftMap H (points l.dom) := ⟨hL.maps, hL.inj.mono H_sub, hL.surj⟩
  obtain ⟨p, q, r, s, hdet, hM⟩ := exists_mob hF.diff hFb hL.diff hlb
  have hch : ∀ z : Hs, l.chart (pt (realMobius p q r s z)) = pt (pk (F z)) := fun z => by
    obtain ⟨m1, m2⟩ := hM z z.2
    rw [hL.chart _ (H_sub m1), ← m2, ext0_eq _ z.2]
  -- the two ends
  obtain ⟨s₀, s₁, t₀, t₁, h, hen, hex, hroom⟩ := N40_4Fin.cell_of_incident ha hc hac hl
  have hin : ∀ z : Hs, pt (pk (F z)) ∈ l.room := fun z => ⟨F z, by rw [← hV]; exact mem_range_self z, rfl⟩
  have hcl : ∀ {u : ℕ → Hs} {v : ℂ}, Tendsto (fun m => pk (F (u m))) atTop (𝓝 v) → pt v ∈ closure l.room := fun hu =>
    mem_closure_of_tendsto ((OnePoint.continuous_coe.tendsto _).comp hu) (Eventually.of_forall fun m => hin _)
  have hsI : e.1.1 ∈ Icc (0:ℝ) 1 := ⟨hE.s0, hE.slt.le.trans hE.s1⟩
  have hsI' : e.1.2 ∈ Icc (0:ℝ) 1 := ⟨hE.s0.trans hE.slt.le, hE.s1⟩
  have h0 := ends_only ha hc hac h hroom hsI hE.t0 hE.opening (hcl hE.low)
  have h1 := ends_only ha hc hac h hroom hsI' hE.t1 hE.closing (hcl hE.high)
  have hslt := hE.slt
  have hslt' := h.slt
  have e0 : e.1.1 = s₀ := by
    rcases h0 with h0 | h0
    · exact h0
    · rcases h1 with h1 | h1 <;> rw [h0, h1] at hslt
      · exact absurd hslt (not_lt.2 hslt'.le)
      · exact absurd hslt (lt_irrefl _)
  have e1 : e.1.2 = s₁ := by
    rcases h1 with h1 | h1
    · rw [e0, h1] at hslt; exact absurd hslt (lt_irrefl _)
    · exact h1
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have key : ∀ {u : ℕ → Hs} {x₀ : Sph}, x₀ ∈ closure half → Tendsto (fun m => pt (pk (F (u m)))) atTop (𝓝 (l.chart x₀)) →
      Tendsto (fun m => pt (realMobius p q r s (u m))) atTop (𝓝 x₀) := fun {u x₀} hx ht =>
    N48_4Fin.tendsto_of_inj hK hv.2.2.1 hv.2.2.2.1.injOn (fun m => half_cl (hM _ (u m).2).1) hx (ht.congr fun m => (hch _).symm)
  have k0 := key (u := dn) (x₀ := pt 0) (N4_5.pt_mem_closure_half (by simp)) (by
    rw [show l.chart (pt 0) = l.entry from rfl, hen, ← e0]; exact (OnePoint.continuous_coe.tendsto _).comp hE.low)
  have k1 := key (u := fr) (x₀ := pole) N4_5.pole_mem_closure_half (by
    rw [show l.chart pole = l.exit from rfl, hex, ← e1]; exact (OnePoint.continuous_coe.tendsto _).comp hE.high)
  obtain ⟨ρ, hρ, hρM⟩ := mob_dil hdet (F := map dn atTop) (F' := map fr atTop) (z := fun z : Hs => (z : ℂ))
    (Eventually.of_forall fun z => z.2) (tendsto_map'_iff.2 dn_lim) (tendsto_map'_iff.2 ((N1_1.continuousAt_value 0).tendsto.comp k0))
    (Eventually.of_forall fun z => z.2) (tendsto_map'_iff.2 fr_lim) (tendsto_map'_iff.2 (N29_8Plane.far_of_pole k1))
  -- the scale
  have hρ1 : ρ = 1 := by
    obtain ⟨z, hz, h1⟩ := hF.scale
    obtain ⟨w, hw, hw1, h2⟩ := hs
    rw [hj] at h2
    obtain ⟨h3, h4⟩ := hM z z.2
    have h5 : l.project (realMobius p q r s z) = l.project w := by
      rw [h2, ← h1, ← ext0_eq (F : Hs → ℂ) z.2, h4]; rfl
    have h6 := (hL.inj.mono H_sub) h3 hw (hG (dom_gap hl (hL.maps h3)) (dom_gap hl (hL.maps hw)) h5)
    rw [hρM _ z.2] at h6
    have h7 := congrArg norm h6
    rw [norm_mul, hz, hw1, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_one] at h7
    exact h7
  intro z hz
  rw [(hM z hz).2, hρM z hz, hρ1, Complex.ofReal_one, one_mul]

end IGBlueprint.Lib.N42_4Fin

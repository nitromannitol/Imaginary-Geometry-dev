import IGBlueprint.Lib.N11_4SdpLna

/-!
# Node 11.4, `LaneStep` at the bottom

`Lnb`: a chart from the bottom to the top whose two sides are simple curves. `lnb_agree`: two such charts whose sides match near the bottom,
with words which have the same readings, agree there. After `N11_4RdpAgr`, where the sides are shields.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N9_3Fin IGBlueprint.Lib.N11_4Rdp

local notation "I" => unitInterval

/-- A chart from the bottom to the top whose sides are the curves `c`. -/
structure Lnb (f : SphereMap) (U : Region) (c : Side → Curve) : Prop where
  strip : StripChart f U (pt 0) pole
  curves : ∀ s, (c s).Simple ∧ halfChord (c s)
  sides : ∀ s, bank f s = (c s).openTrace
  off : ∀ s, Disjoint U (c s).trace
  sub : U ⊆ half

variable {f g : SphereMap} {U V : Region} {c d : Side → Curve} {h : ℝ}

theorem Lnb.image (H : Lnb f U c) : f '' half = U := H.strip.1.1.1.2.2.1.image_eq

/-- A point of the closed picture is in the region or on a side. -/
theorem Lnb.closed (H : Lnb f U c) {q : Sph} (hq : q ∈ f '' closure half) : q ∈ U ∨ ∃ s, q ∈ (c s).trace := by
  obtain ⟨z, hz, rfl⟩ := hq
  by_cases hh : z ∈ half
  · exact Or.inl (H.image ▸ mem_image_of_mem f hh)
  · right
    rcases ray_of ⟨hz, hh⟩ with rfl | rfl | ⟨s, hs⟩
    · exact ⟨.left, 1, ⟨zero_le_one, le_rfl⟩, by rw [H.strip.1.2.2]; exact (H.curves .left).2.2.1⟩
    · exact ⟨.left, 0, ⟨le_rfl, zero_le_one⟩, by rw [H.strip.1.2.1]; exact (H.curves .left).2.1⟩
    · have : f z ∈ (c s).openTrace := H.sides s ▸ mem_image_of_mem f hs
      exact ⟨s, image_mono Ioo_subset_Icc_self this⟩

theorem Lnb.half' (H : Lnb f U c) : f '' closure half ⊆ closure half := by
  refine H.strip.1.1.2.image_closure.trans ?_
  rw [H.image]; exact closure_mono H.sub

/-- **The region near the bottom.** -/
theorem lnb_region (H : Lnb f U c) (K : Lnb g V d) (hm : ∀ s, OrderedMatch (End.bottom.near h) (c s) (d s)) {q : Sph} (hq : q ∈ U)
    (hZ : q ∈ End.bottom.near h) : q ∈ V := by
  by_contra hn
  have hf := H.strip
  have hg := K.strip
  have qg : q ∉ g '' closure half := fun k => by
    rcases K.closed k with k | ⟨s, k⟩
    · exact hn k
    · exact disjoint_left.1 (H.off s) hq (trace_match (hm s) k hZ)
  obtain ⟨σ, s1, s2, s3⟩ := exists_sigma' hf hg H.curves K.curves H.sides K.sides hm
  have hr := Real.exp_pos (-h)
  set l : ℂ := -((Real.exp (-h) / 2 : ℝ) : ℂ) * Complex.I with hl
  have ln : ‖l‖ < Real.exp (-h) := by
    rw [hl, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have lo : pt l ∉ closure half := fun k => by
    rcases N1_1.mem_cl_cases k with k | ⟨z, hz, k⟩
    · exact OnePoint.coe_ne_infty _ k
    · rw [← OnePoint.coe_injective k, hl] at hz
      rw [Complex.mul_I_im, Complex.neg_re, Complex.ofReal_re] at hz
      linarith
  have hpU : pole ∉ U := fun k => by
    obtain ⟨z, -, e⟩ := H.sub k
    exact OnePoint.coe_ne_infty _ e
  have val : ∀ {φ : SphereMap} {W : Region}, StripChart φ W (pt 0) pole → ∀ x : ℝ, φ (realPt x) = pt (localCoord φ x) :=
    fun hT x => (N17_2Chart.pt_value (ne_pole hT (z := (x : ℂ)) (by simp))).symm
  induction q using OnePoint.rec with
  | infty => exact hpU hq
  | coe p =>
    refine no_split hf hg hpU s1 s2 (r := Real.exp (-h)) (fun x hx => ?_) (mem_near_pt.1 hZ) ln hq qg (fun k => lo (H.half' k)) (fun k => lo (K.half' k))
    have h1 := s3 x
    rw [val hf, val hg, mem_near_pt, mem_near_pt] at h1
    exact OnePoint.coe_injective (h1 hx)

/-- **The accesses near the bottom.** -/
theorem lnb_access (H : Lnb f U c) (K : Lnb g V d) (hm : ∀ s, OrderedMatch (End.bottom.near h) (c s) (d s)) {W W' : Word} {σ : Side}
    {a b : Side → ℝ} (R : ReadsD (End.bottom.near h) σ a b W f) (R' : ReadsD (End.bottom.near h) σ a b W' g) {u : Sph}
    (hu : u ∈ closure half \ half) (hZ : f u ∈ End.bottom.near h) : (⟨W, f⟩ : ChordData).matchesAt ⟨W', g⟩ u := by
  have hf := H.strip
  have hg := K.strip
  have half_real : ∀ x : ℝ, realPt x ∉ half := fun x => N15_1.pt_notMem_half (z := (x : ℂ)) (by simp)
  obtain ⟨v, hv, e, hr⟩ : ∃ v ∈ closure half \ half, f u = g v ∧ (⟨W, f⟩ : ChordData).sameReading ⟨W', g⟩ u v := by
    rcases ray_of hu with rfl | rfl | ⟨s, hs⟩
    · rw [hf.1.2.2] at hZ
      exact absurd hZ (pole_far h)
    · exact ⟨pt 0, hu, by rw [hf.1.2.1, hg.1.2.1], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨x, hx, rfl⟩ := hs
      have hx : 0 < s.sign * x := hx
      have ex : s.sign * (s.sign * x) = x := by rw [← mul_assoc, sign_sq, one_mul]
      obtain ⟨θ, pθ⟩ := bank_par hf (H.curves s).1 (H.curves s).2 (H.sides s)
      obtain ⟨χ, pχ⟩ := bank_par hg (K.curves s).1 (K.curves s).2 (K.sides s)
      obtain ⟨T, C⟩ := exists_cor pθ pχ (hm s)
      obtain ⟨y, hy, t⟩ := C.right _ hx
      have hz' : f (realPt (s.sign * (s.sign * x))) ∈ End.bottom.near h := by rw [ex]; exact hZ
      have e1 := C.same _ y hx hy t (Or.inl hz')
      have hcum := read_same (N10_9Fin.isOpen_near .bottom h) hf C R R' hx hy t hz'
      have ab : ∀ z : ℝ, 0 < s.sign * z → |z| = s.sign * z := fun z hz => by
        have h1 : |s.sign * z| = |z| := by rw [abs_mul, show |s.sign| = 1 by cases s <;> norm_num [Side.sign, Side.select], one_mul]
        rw [← h1, abs_of_pos hz]
      have hy' : s.sign * (s.sign * y) = y := by rw [← mul_assoc, sign_sq, one_mul]
      rw [ex] at e1
      refine ⟨realPt (s.sign * y), ⟨N7_3Fin.realPt_mem _, half_real _⟩, e1, Or.inr (Or.inr ⟨s, x, hx, s.sign * y, ?_, rfl, rfl, ?_⟩)⟩
      · show 0 < s.sign * (s.sign * y); rw [hy']; exact hy
      · show W.cum s |x| = W'.cum s |s.sign * y|
        rw [ab x hx, ab (s.sign * y) (by rw [hy']; exact hy), hy']
        exact hcum
  refine ⟨v, hv, e, hr, ?_⟩
  show Tendsto (InverseOn g half ∘ f) _ _
  have hinv := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hg.1.1.2 hg.2
  have h1 : Tendsto f (𝓝[half] u) (𝓝 (f u)) := ((hf.1.1.2 u hu.1).mono subset_closure).tendsto
  have h2 : ∀ᶠ z in 𝓝[half] u, f z ∈ V := by
    filter_upwards [h1.eventually ((N10_9Fin.isOpen_near .bottom h).mem_nhds hZ), self_mem_nhdsWithin] with z h3 h4
    exact lnb_region H K hm (H.image ▸ mem_image_of_mem f h4) h3
  have h3 := (hinv _ ⟨v, hv.1, rfl⟩).tendsto
  rw [inv_right hg.2 hv.1, ← e] at h3
  have h4 : Tendsto f (𝓝[half] u) (𝓝[g '' closure half] (f u)) :=
    tendsto_nhdsWithin_iff.2 ⟨h1, h2.mono fun z hz => image_mono subset_closure (K.image.symm ▸ hz : f z ∈ g '' half)⟩
  refine (h3.comp h4).congr' ?_
  filter_upwards [h2] with z hz
  rw [← K.image] at hz
  obtain ⟨y, hy, e2⟩ := hz
  obtain ⟨k1, k2⟩ := N14_1.inverseOn_spec (f := g) (K := half) ⟨y, hy, rfl⟩
  show InverseOn _ _ (f z) = InverseOn _ _ (f z)
  rw [← e2, inv_right hg.2 (subset_closure hy)]
  exact (hg.2 (subset_closure k1) (subset_closure hy) k2).symm

/-- **Agreement near the bottom.** -/
theorem lnb_agree (H : Lnb f U c) (K : Lnb g V d) (hm : ∀ s, OrderedMatch (End.bottom.near h) (c s) (d s)) {W W' : Word} {σ : Side}
    {a b : Side → ℝ} (R : ReadsD (End.bottom.near h) σ a b W f) (R' : ReadsD (End.bottom.near h) σ a b W' g) :
    (⟨W, f⟩ : ChordData).agrees ⟨W', g⟩ (End.bottom.near h) := by
  have hm' := fun s => match_symm (hm s)
  refine ⟨?_, fun u hu hZ => lnb_access H K hm R R' hu hZ, fun u hu hZ => lnb_access K H hm' R' R hu hZ⟩
  show f '' half ∩ _ = g '' half ∩ _
  rw [H.image, K.image]
  exact Subset.antisymm (fun _ hq => ⟨lnb_region H K hm hq.1 hq.2, hq.2⟩) fun _ hq => ⟨lnb_region K H hm' hq.1 hq.2, hq.2⟩

end IGBlueprint.Lib.N11_4Sdp

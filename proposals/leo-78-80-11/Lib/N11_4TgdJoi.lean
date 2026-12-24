import IGBlueprint.Lib.N11_4AvgMod
import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.N11_4SrgCom
import IGBlueprint.Lib.N11_4TfrSid

/-! # Node 11.4, the readings of the alternative chord: joins in the half plane

`join_in`: two points of an open connected set of the half plane, or boundary points with germs in it, are joined by a compact connected set in it. `cross_ray`: such a set which joins the two
sides of `0` near `0` meets each one which joins `0` to a point of the line farther out. `escape`: a compact set on one side of the line is passed on the other side. -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Rch (pt_half)

theorem pt_i {x t : ℝ} (ht : 0 < t) : pt ((x : ℂ) + t * I) ∈ half := pt_half.2 (by simpa using ht)

/-- Points above a real point which has a germ in `O`. -/
theorem above {O : Set Sph} {x : ℝ} (h : ∀ᶠ z in 𝓝[half] (realPt x), z ∈ O) : ∃ τ > 0, ∀ t ∈ Ioc (0 : ℝ) τ, pt ((x : ℂ) + t * I) ∈ O := by
  have h1 : Tendsto (fun t : ℝ => pt ((x : ℂ) + t * I)) (𝓝[>] 0) (𝓝[half] (realPt x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => pt ((x : ℂ) + t * I) := OnePoint.continuous_coe.comp (by fun_prop)
      simpa [realPt] using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht using pt_i ht
  obtain ⟨τ, hτ, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h1.eventually h)
  exact ⟨τ, hτ, fun t ht => hs ht⟩

/-- The part of the closed half plane which a point of the line and `O` make. -/
theorem stalk {O : Set Sph} {x : ℝ} (h : ∀ᶠ z in 𝓝[half] (realPt x), z ∈ O) :
    ∃ (S : Set ℂ) (z : ℂ), IsCompact S ∧ IsPreconnected S ∧ (x : ℂ) ∈ S ∧ z ∈ S ∧ 0 < z.im ∧ pt z ∈ O ∧ ∀ w ∈ S, w = x ∨ 0 < w.im ∧ pt w ∈ O := by
  obtain ⟨τ, hτ, hs⟩ := above h
  have c : Continuous fun t : ℝ => (x : ℂ) + t * I := by fun_prop
  refine ⟨(fun t : ℝ => (x : ℂ) + t * I) '' Icc 0 τ, (x : ℂ) + τ * I, isCompact_Icc.image c, isPreconnected_Icc.image _ c.continuousOn,
    ⟨0, ⟨le_rfl, hτ.le⟩, by simp⟩, ⟨τ, ⟨hτ.le, le_rfl⟩, rfl⟩, by simpa using hτ, hs _ ⟨hτ, le_rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · left; rw [← h0]; simp
  · right; exact ⟨by simpa using h0, hs t ⟨h0, ht.2⟩⟩

/-- **Two points of an open connected set are joined in it.** -/
theorem join_open {O : Set Sph} (hO : IsOpen O) (hc : IsPreconnected O) (hh : O ⊆ half) {z w : ℂ} (hz : pt z ∈ O) (hw : pt w ∈ O) :
    ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ z ∈ S ∧ w ∈ S ∧ ∀ v ∈ S, 0 < v.im ∧ pt v ∈ O := by
  have e : pt '' (pt ⁻¹' O) = O := image_preimage_eq_of_subset fun p hp => by obtain ⟨v, -, e⟩ := hh hp; exact ⟨v, e⟩
  have h1 : IsPreconnected (pt ⁻¹' O) := OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 (e.symm ▸ hc)
  have h2 : IsPathConnected (pt ⁻¹' O) := (hO.preimage OnePoint.continuous_coe).isConnected_iff_isPathConnected.1 ⟨⟨z, hz⟩, h1⟩
  obtain ⟨γ, hγ⟩ := h2.joinedIn z hz w hw
  exact ⟨range γ, isCompact_range γ.continuous, isPreconnected_range γ.continuous, ⟨0, γ.source⟩, ⟨1, γ.target⟩,
    by rintro _ ⟨t, rfl⟩; exact ⟨pt_half.1 (hh (hγ t)), hγ t⟩⟩

/-- **Two points of the line with germs in an open connected set are joined in it.** -/
theorem join_in {O : Set Sph} (hO : IsOpen O) (hc : IsPreconnected O) (hh : O ⊆ half) {x y : ℝ} (hx : ∀ᶠ z in 𝓝[half] (realPt x), z ∈ O)
    (hy : ∀ᶠ z in 𝓝[half] (realPt y), z ∈ O) :
    ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ (x : ℂ) ∈ S ∧ (y : ℂ) ∈ S ∧ ∀ v ∈ S, v = x ∨ v = y ∨ 0 < v.im ∧ pt v ∈ O := by
  obtain ⟨A, a, A1, A2, A3, A4, -, A5, A6⟩ := stalk hx
  obtain ⟨B, b, B1, B2, B3, B4, -, B5, B6⟩ := stalk hy
  obtain ⟨S, S1, S2, S3, S4, S5⟩ := join_open hO hc hh A5 B5
  refine ⟨A ∪ S ∪ B, (A1.union S1).union B1, (A2.union a A4 S3 S2).union b (Or.inr S4) B4 B2, Or.inl (Or.inl A3), Or.inr B3, ?_⟩
  rintro v ((h | h) | h)
  · exact (A6 v h).imp id Or.inr
  · exact Or.inr (Or.inr (S5 v h))
  · exact (B6 v h).elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h)

/-- The line from `a` on, on the side `s`, with the pole. -/
def rayTo (s : Side) (a : ℝ) : Set Sph := insert pole ((fun r : ℝ => realPt (s.sign * r)) '' Ici a)

theorem sgn (s : Side) : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
theorem sgn_sq (s : Side) : s.sign * s.sign = 1 := by rcases sgn s with h | h <;> rw [h] <;> norm_num
theorem sgn_sgn (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by rw [← mul_assoc, sgn_sq, one_mul]

theorem ray_conn (s : Side) (a : ℝ) : IsPreconnected (rayTo s a) := by
  have e : rayTo s a = N11_4Srg.bk s.opp (-a) := by
    unfold rayTo N11_4Srg.bk
    congr 1; ext p; constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨-r, neg_le_neg hr, ?_⟩
      cases s <;> simp [Side.sign, Side.opp]
    · rintro ⟨r, hr, rfl⟩
      refine ⟨-r, by show a ≤ -r; linarith, ?_⟩
      cases s <;> simp [Side.sign, Side.opp]
  rw [e]; exact N11_4Srg.bk_conn _ _

theorem ray_closed (s : Side) (a : ℝ) : IsClosed (rayTo s a) := by
  rw [OnePoint.isClosed_iff_of_mem (Or.inl rfl)]
  have e : ((↑) : ℂ → Sph) ⁻¹' rayTo s a = {z : ℂ | z.im = 0} ∩ {z : ℂ | a ≤ s.sign * z.re} := by
    ext z; constructor
    · rintro (h | ⟨r, hr, h⟩)
      · exact absurd h (OnePoint.coe_ne_infty z)
      · have : ((s.sign * r : ℝ) : ℂ) = z := OnePoint.coe_injective h
        subst this
        refine ⟨ofReal_im _, ?_⟩
        show a ≤ s.sign * ((s.sign * r : ℝ) : ℂ).re
        rw [ofReal_re, sgn_sgn]; exact hr
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨s.sign * z.re, h2, congrArg pt (Complex.ext (by rw [ofReal_re, sgn_sgn]) (by rw [ofReal_im]; exact h1.symm))⟩
  rw [e]
  exact (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))

/-- **Crossing.** A set `G` which joins `0` to the point `s a`, with only these two points on the line, meets each set which joins `x` and `-x` for `x` nearer than `a`. -/
theorem cross_ray {s : Side} {a x : ℝ} (hx : 0 < x) (hxa : x < a) {G Z : Set ℂ} (hG : IsCompact G) (cG : IsPreconnected G) (h0 : (0 : ℂ) ∈ G)
    (ha : ((s.sign * a : ℝ) : ℂ) ∈ G) (iG : ∀ z ∈ G, z = 0 ∨ z = ((s.sign * a : ℝ) : ℂ) ∨ 0 < z.im) (hZ : IsCompact Z) (cZ : IsPreconnected Z)
    (h1 : ((x : ℝ) : ℂ) ∈ Z) (h2 : ((-x : ℝ) : ℂ) ∈ Z) (iZ : ∀ z ∈ Z, z = ((x : ℝ) : ℂ) ∨ z = ((-x : ℝ) : ℂ) ∨ 0 < z.im) : ∃ z ∈ Z, z ∈ G := by
  have imG : ∀ z ∈ G, 0 ≤ z.im := fun z hz => by
    rcases iG z hz with rfl | rfl | h
    exacts [le_rfl, (ofReal_im _).ge, h.le]
  have imZ : ∀ z ∈ Z, 0 ≤ z.im := fun z hz => by
    rcases iZ z hz with rfl | rfl | h
    exacts [(ofReal_im _).ge, (ofReal_im _).ge, h.le]
  have mG : realPt (s.sign * a) ∈ pt '' G := ⟨_, ha, rfl⟩
  have mR : realPt (s.sign * a) ∈ rayTo s a := Or.inr ⟨a, mem_Ici.2 le_rfl, rfl⟩
  obtain ⟨z, hz, hzT⟩ := N11_4Avg.cross hZ cZ imZ h2 h1 (by linarith) hx (T := pt '' G ∪ rayTo s a)
    ((hG.image OnePoint.continuous_coe).isClosed.union (ray_closed s a))
    ((cG.image _ OnePoint.continuous_coe.continuousOn).union _ mG mR (ray_conn s a)) (Or.inr (Or.inl rfl)) (Or.inl ⟨0, h0, rfl⟩) (by
      rintro p (⟨w, hw, rfl⟩ | (rfl | ⟨r, -, rfl⟩))
      · exact StrongMarkov.pt_mem_closure_half' (imG w hw)
      · exact N17_2Chart.pole_mem
      · exact StrongMarkov.pt_mem_closure_half' (by simp))
  refine ⟨z, hz, ?_⟩
  rcases hzT with ⟨w, hw, e⟩ | h | ⟨r, hr, e⟩
  · rwa [← show w = z from OnePoint.coe_injective e]
  · exact absurd h (OnePoint.coe_ne_infty z)
  · exfalso
    have e : ((s.sign * r : ℝ) : ℂ) = z := OnePoint.coe_injective e
    have hr : a ≤ r := hr
    have sr : s.sign * (s.sign * r) = r := sgn_sgn s r
    rcases iZ z hz with h | h | h
    · have : s.sign * r = x := ofReal_injective (e.trans h)
      rw [this] at sr
      rcases sgn s with k | k <;> rw [k] at sr <;> linarith
    · have : s.sign * r = -x := ofReal_injective (e.trans h)
      rw [this] at sr
      rcases sgn s with k | k <;> rw [k] at sr <;> linarith
    · rw [← e, ofReal_im] at h
      exact lt_irrefl _ h

/-- A narrow strip along the line, on the side `s`, from `x` on. -/
def strip (s : Side) (x η : ℝ) : Set ℂ := {z | x < s.sign * z.re ∧ 0 < z.im ∧ z.im < η}

theorem strip_conv (s : Side) (x η : ℝ) : Convex ℝ (strip s x η) := by
  have e : strip s x η = {z : ℂ | x < s.sign * z.re} ∩ ({z : ℂ | 0 < z.im} ∩ {z : ℂ | z.im < η}) := rfl
  rw [e]
  refine Convex.inter ?_ ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt η))
  exact convex_halfSpace_gt (IsLinearMap.mk (fun a b => by simp; ring) fun c a => by simp; ring) x

/-- A compact set of the closed half plane whose points on the line are not beyond `x` is off a narrow strip. -/
theorem strip_off {s : Side} {x : ℝ} {G : Set ℂ} (hG : IsCompact G) (h : ∀ z ∈ G, x ≤ s.sign * z.re → 0 < z.im) :
    ∃ η > 0, ∀ z ∈ G, z ∉ strip s x η := by
  have c1 : IsCompact (G ∩ {z : ℂ | x ≤ s.sign * z.re}) := hG.inter_right (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
  rcases (G ∩ {z : ℂ | x ≤ s.sign * z.re}).eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun z hz hs => ?_⟩
    have : z ∈ G ∩ {z : ℂ | x ≤ s.sign * z.re} := ⟨hz, le_of_lt hs.1⟩
    rw [h0] at this; exact this
  · obtain ⟨w, hw, hm⟩ := c1.exists_isMinOn h0 Complex.continuous_im.continuousOn
    refine ⟨w.im, h w hw.1 hw.2, fun z hz hs => ?_⟩
    exact absurd hs.2.2 (not_lt.2 (hm ⟨hz, le_of_lt hs.1⟩))

theorem strip_up (s : Side) (x η : ℝ) : pt '' strip s x η ⊆ half := by rintro _ ⟨z, hz, rfl⟩; exact pt_half.2 hz.2.1

theorem strip_pole (s : Side) (x : ℝ) {η : ℝ} (hη : 0 < η) : pole ∈ closure (pt '' strip s x η) := by
  refine N15_3Acc.pole_mem_closure fun S => ?_
  refine ⟨((s.sign * (|x| + |S| + 1) : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * I, ⟨?_, ?_, ?_⟩, ?_⟩
  · have : (((s.sign * (|x| + |S| + 1) : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * I).re = s.sign * (|x| + |S| + 1) := by simp
    rw [this, sgn_sgn]; linarith [le_abs_self x, abs_nonneg S]
  · simp; exact hη
  · simp; linarith
  · have h1 := abs_re_le_norm (((s.sign * (|x| + |S| + 1) : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * I)
    have : (((s.sign * (|x| + |S| + 1) : ℝ) : ℂ) + ((η / 2 : ℝ) : ℂ) * I).re = s.sign * (|x| + |S| + 1) := by simp
    rw [this, abs_mul] at h1
    have h2 : |s.sign| = 1 := by rcases sgn s with h | h <;> rw [h] <;> simp
    rw [h2, one_mul, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self S, abs_nonneg x]

end IGBlueprint.Lib.N11_4Tgd

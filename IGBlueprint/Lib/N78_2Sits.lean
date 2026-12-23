import IGBlueprint.Lib.N78_2Mark

/-! Generic lemmas for `chamber_data`: a ribbon inside a chamber, the values of the far word on the receiver,
the edge angle over one turn and the outer datum. -/

set_option autoImplicit false
noncomputable section

open IGBlueprint MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_2Sits

open IGBlueprint.Lib.N78_2Host IGBlueprint.Lib.N78_2Mark

/-- A ribbon inside a disk of the band with the same ends sits in it, and its flank accesses are the preimages. -/
theorem sits_host {M : ℝ} (Z : Ribbon) (hZ : Z.valid) {G : Set Sph} {f : SphereMap}
    (hf : StripChart f G Z.entry Z.exit) (houter : Z.outer ⊆ G) (hG : G ⊆ N78_2Host.band M)
    (hflank : Z.endFlanks ⊆ line 0 ∪ line M)
    (hfull : ∀ u ∈ closure half \ half, Z.chart u ∈ Z.endFlanks → ∃ δ > 0, ∀ᶠ x in 𝓝[half] u,
      connectedComponentIn (sBall (Z.chart u) δ \ (line 0 ∪ line M)) (Z.chart x) ⊆ Z.outer) :
    Z.sitsIn f G ∧ ∀ u ∈ closure half, ∀ z : Sph, Z.chart u ∈ Z.endFlanks → Z.access f u z →
      z ∈ closure half ∧ f z = Z.chart u := by
  have hf' := hf
  obtain ⟨⟨⟨⟨_, _, fbij, _, _⟩, fcont⟩, f0, f1⟩, finj⟩ := hf'
  obtain ⟨⟨⟨⟨_, _, hbij, _, _⟩, hcont⟩, hc0, hc1⟩, -⟩ := hZ
  have lim : ∀ u ∈ closure half, Tendsto Z.chart (𝓝[half] u) (𝓝 (Z.chart u)) := fun u hu =>
    (hcont u hu).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  have mem : ∀ u : Sph, ∀ᶠ a in 𝓝[half] u, Z.chart a ∈ G := fun u => by
    filter_upwards [self_mem_nhdsWithin] with a ha using houter (hbij.mapsTo ha)
  have acc : ∀ u ∈ closure half, ∀ x0 ∈ closure half, f x0 = Z.chart u → Z.access f u x0 := by
    intro u hu x0 hx0 h
    refine tendsto_inverseOn fcont fbij (x := x0) (fun z hz e => finj hz hx0 e) (g := Z.chart)
      (l := 𝓝[half] u) ?_ (mem u)
    rw [h]
    exact lim u hu
  have pre : ∀ u ∈ closure half, ∃ x0 ∈ closure half, f x0 = Z.chart u := by
    intro u hu
    have h : Z.chart u ∈ closure G := by
      haveI := nhdsWithin_half_neBot hu
      exact mem_closure_of_tendsto (lim u hu) (mem u)
    rw [← chart_image hf] at h
    exact h
  have uniq : ∀ u ∈ closure half, ∀ z : Sph, Z.access f u z →
      ∀ x0 ∈ closure half, f x0 = Z.chart u → z = x0 := by
    intro u hu z h x0 hx0 e
    haveI := nhdsWithin_half_neBot hu
    exact tendsto_nhds_unique h (acc u hu x0 hx0 e)
  have flank : ∀ u ∈ closure half, ∀ z : Sph, Z.access f u z → z ∈ closure half ∧ f z = Z.chart u := by
    intro u hu z h
    obtain ⟨x0, hx0, e⟩ := pre u hu
    obtain rfl := uniq u hu z h x0 hx0 e
    exact ⟨hx0, e⟩
  refine ⟨⟨hf.1, houter, ?_, ?_, ?_⟩, fun u hu z _ h => flank u hu z h⟩
  · exact acc _ pt_zero_mem_closure_half _ pt_zero_mem_closure_half (f0.trans hc0.symm)
  · exact acc _ pole_mem_closure_half _ pole_mem_closure_half (f1.trans hc1.symm)
  · intro u hu z hflk hacc
    obtain ⟨hz, ez⟩ := flank u hu.1 z hacc
    have : ∃ yv : ℂ, pt yv = Z.chart u := by
      rcases hflank hflk with ⟨w, _, e⟩ | ⟨w, _, e⟩
      · exact ⟨w, e⟩
      · exact ⟨w, e⟩
    obtain ⟨yv, ey⟩ := this
    obtain ⟨δ, hδ, hfu⟩ := hfull u hu hflk
    rw [← ey] at hfu
    haveI := nhdsWithin_half_neBot hu.1
    obtain ⟨r, hr, hdisk⟩ := N78_2Host.halfDisk (M := M) (y0 := yv) hδ (ey ▸ lim u hu.1) ((mem u).mono fun a ha => hG ha) hfu
    have hflim : Tendsto f (𝓝[half] z) (𝓝 (pt yv)) :=
      ey ▸ ez ▸ (fcont z hz).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
    have hnb : pt '' ball yv r ∈ 𝓝 (pt yv) :=
      (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨yv, mem_ball_self hr, rfl⟩
    filter_upwards [hflim.eventually hnb, self_mem_nhdsWithin] with x hx1 hx2
    obtain ⟨p, hp, ep⟩ := hx1
    obtain ⟨p', hp', ep'⟩ := hG (fbij.mapsTo hx2)
    have : p' = p := OnePoint.coe_injective (ep'.trans ep.symm)
    exact ep ▸ hdisk p hp (this ▸ hp')

/-- A receiver in the closure of a disk of the band is relatively open in the frontier of the disk. -/
theorem receiver_frontier {M : ℝ} {Rc G : Set Sph} (hRc : ∃ O, IsOpen O ∧ Rc = O ∩ line M)
    (hG : G ⊆ N78_2Host.band M) (hcl : Rc ⊆ closure G) :
    ∃ O, IsOpen O ∧ Rc = O ∩ closure (line M) ∩ frontier G := by
  obtain ⟨O, hO, hRO⟩ := hRc
  refine ⟨O ∩ {pole}ᶜ, hO.inter isOpen_compl_singleton, subset_antisymm ?_ ?_⟩
  · intro x hx
    have h : x ∈ O ∩ line M := hRO ▸ hx
    obtain ⟨hxO, z, hz, rfl⟩ := h
    refine ⟨⟨⟨hxO, OnePoint.coe_ne_infty z⟩, subset_closure ⟨z, hz, rfl⟩⟩, hcl hx, fun hi => ?_⟩
    exact Set.disjoint_left.1 (disjoint_band M) (hG (interior_subset hi)) (Or.inr ⟨z, hz, rfl⟩)
  · rintro x ⟨⟨⟨hxO, hxp⟩, hxc⟩, _⟩
    rw [hRO]
    exact ⟨hxO, (closure_line_subset M hxc).resolve_left hxp⟩

/-- The far word takes the value `ρ` on the whole receiver, also at the exceptional heights. -/
theorem far_value {g : SphereMap} {U : Region} {a b : Sph} (hg : StripChart g U a b) {M : ℝ}
    {Rc : Set Sph} (hRc : ∃ O, IsOpen O ∧ Rc = O ∩ line M) (ha : a ∉ line M)
    (Ch : Set ℝ) (hCh : ∀ R, (Ch ∩ Icc (-R) R).Finite) (F : Side → ℝ → ℝ) (ρ : Side → ℝ) (w : Word)
    (hup : ∀ x t : ℝ, g (realPt x) ∈ line M → 1 ≤ t → g (realPt (t * x)) ∈ line M)
    (hfar : ∀ (s : Side) (r u : ℝ), 0 ≤ r → g (realPt (s.sign * r)) = pt ((M : ℂ) + u * Complex.I) →
      u ∉ Ch → w.cum s r = F s u)
    (hF : ∀ (s : Side) (u : ℝ), u ∉ Ch → pt ((M : ℂ) + u * Complex.I) ∈ Rc → F s u = ρ s)
    (s : Side) (t : ℝ) (ht : 0 ≤ t) (h : g (realPt (s.sign * t)) ∈ Rc) : w.cum s t = ρ s := by
  obtain ⟨O, hO, hRO⟩ := hRc
  have hg' := hg
  obtain ⟨⟨⟨_, gcont⟩, g0, -⟩, ginj⟩ := hg'
  have hb : g (realPt (s.sign * t)) ∈ O ∩ line M := hRO ▸ h
  obtain ⟨hgO, z, hz, ez⟩ := hb
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht fun e => ha ?_
    refine ⟨z, hz, ?_⟩
    rw [ez, ← e, mul_zero, ← g0]
    rfl
  set y : ℝ := z.im with hy
  have ezy : z = (M : ℂ) + y * Complex.I := by
    have h1 : z.re = M := hz
    rw [← h1]
    exact (Complex.re_add_im z).symm
  set γ : ℝ → Sph := fun r => g (realPt (s.sign * r)) with hγ
  have γc : Tendsto γ (𝓝[>] t) (𝓝 (γ t)) :=
    (((continuousOn_boundary gcont s).continuousAt (Ici_mem_nhds ht0)).tendsto).mono_left
      nhdsWithin_le_nhds
  set T : Set Sph := (fun u : ℝ => pt ((M : ℂ) + u * Complex.I)) '' ((Ch ∩ Icc (-(|y|+1)) (|y|+1)) \ {y})
    with hT
  have Tc : IsClosed T := (((hCh _).diff).image _).isClosed
  have hγt : γ t = pt ((M : ℂ) + y * Complex.I) := by rw [← ezy, ez]
  have nT : γ t ∉ T := by
    rintro ⟨u, ⟨-, hu⟩, e⟩
    rw [hγt] at e
    have := congrArg Complex.im (OnePoint.coe_injective e)
    simp at this
    exact hu this
  have nb : pt '' ball z 1 ∈ 𝓝 (γ t) := by
    rw [show γ t = pt z from ez.symm]
    exact (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨z, mem_ball_self one_pos, rfl⟩
  have key : ∀ᶠ r in 𝓝[>] t, t < r ∧ w.cum s r = w.cum s t ∧ γ r ∈ O ∧ γ r ∉ T ∧ γ r ∈ pt '' ball z 1 := by
    have h1 : ∀ᶠ r in 𝓝[>] t, w.cum s r = w.cum s t :=
      (cum_right w s t).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    filter_upwards [self_mem_nhdsWithin, h1, γc.eventually (hO.mem_nhds hgO),
      γc.eventually (Tc.isOpen_compl.mem_nhds nT), γc.eventually nb] with r a b c d e
    exact ⟨a, b, c, d, e⟩
  obtain ⟨r, hr, hc, hrO, hrT, v, hv, ev⟩ := key.exists
  have hline : γ r ∈ line M := by
    have h1 := hup (s.sign * t) (r / t) (show γ t ∈ line M from ⟨z, hz, ez⟩)
      ((one_le_div ht0).2 hr.le)
    rwa [show r / t * (s.sign * t) = s.sign * r by field_simp] at h1
  obtain ⟨z', hz', ez'⟩ := hline
  have : v = z' := OnePoint.coe_injective (ev.trans ez'.symm)
  subst this
  set u : ℝ := v.im with hu
  have ev' : v = (M : ℂ) + u * Complex.I := by
    have h1 : v.re = M := hz'
    rw [← h1]
    exact (Complex.re_add_im v).symm
  have hγr : γ r = pt ((M : ℂ) + u * Complex.I) := by rw [← ev', ev]
  have uy : u ≠ y := by
    intro e
    have : γ r = γ t := by rw [hγr, hγt, e]
    have h1 := ginj (realPt_mem_closure_half _) (realPt_mem_closure_half _) this
    have h2 : ((s.sign * r : ℝ) : ℂ) = ((s.sign * t : ℝ) : ℂ) := OnePoint.coe_injective h1
    have h3 := Complex.ofReal_injective h2
    have h4 : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
    exact hr.ne' (mul_left_cancel₀ h4 h3)
  have uCh : u ∉ Ch := by
    intro hu'
    refine hrT ⟨u, ⟨⟨hu', ?_⟩, uy⟩, hγr.symm⟩
    have h1 : |u - y| < 1 := by
      refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hv)
      rw [hu, hy, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    have h2 := abs_sub_abs_le_abs_sub u y
    exact abs_le.1 (by linarith)
  have h1 := hfar s r u (ht.trans hr.le) hγr uCh
  rw [← hc, h1]
  refine hF s u uCh ?_
  rw [hRO, ← hγr]
  exact ⟨hrO, ⟨v, hz', ev⟩⟩

/-- The edge angle moves by one turn over one turn of the edge. -/
theorem edge_period {m : ℝ} (hm : 0 < m) {g : ℂ → ℂ}
    (hper : ∀ w, g (w + (2 * π : ℝ) * Complex.I) = g w) {e : ℝ → ℝ} (he : Continuous e)
    (hmono : StrictMono e) (h0 : e 0 = 0) (hr : ∀ y ∈ Ioo (0 : ℝ) (2 * π), e y ∈ Ioo 0 (2 * π))
    (hlim : ∀ y : ℝ, Tendsto g (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((m : ℂ) + y * Complex.I))
      (𝓝 (Complex.exp ((e y : ℂ) * Complex.I)))) :
    ∀ (y : ℝ) (n : ℤ), e (y + n * (2 * π)) = e y + n * (2 * π) := by
  have hex : ∀ y, ∃ k : ℤ, e (y + 2 * π) - e y = k * (2 * π) := by
    intro y
    have shift : Tendsto (fun w => w + (2 * π : ℝ) * Complex.I)
        (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((m : ℂ) + y * Complex.I))
        (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((m : ℂ) + (y + 2 * π : ℝ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [show (m : ℂ) + (y + 2 * π : ℝ) * Complex.I
          = ((m : ℂ) + y * Complex.I) + (2 * π : ℝ) * Complex.I by push_cast; ring]
        exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        simpa using hw
    have h1 := ((hlim (y + 2 * π)).comp shift).congr (fun w => hper w)
    haveI : (𝓝[{w : ℂ | w.re ∈ Ioo 0 m}] ((m : ℂ) + y * Complex.I)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have h : {w : ℂ | w.re ∈ Ioo 0 m} = Complex.re ⁻¹' Ioo 0 m := rfl
      rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
      simp [hm.le]
    have h2 := tendsto_nhds_unique h1 (hlim y)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  choose k hk using hex
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have k1 : ∀ y, (k y : ℝ) = (e (y + 2 * π) - e y) / (2 * π) := fun y => by
    rw [hk y, mul_div_cancel_right₀ _ h2π.ne']
  have kc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (Int.cast ∘ k : ℝ → ℝ) = fun y => (e (y + 2 * π) - e y) / (2 * π) := funext k1
    rw [this]
    exact ((he.comp (continuous_add_const _)).sub he).div_const _
  have kconst : ∀ y, k y = k 0 := fun y => PreconnectedSpace.constant inferInstance kc
  have htop : e (2 * π) ≤ 2 * π := by
    have h1 : Tendsto e (𝓝[<] (2 * π)) (𝓝 (e (2 * π))) := he.continuousAt.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT h2π] with y hy using (hr y hy).2.le
  have hbot : 0 < e (2 * π) := h0 ▸ hmono h2π
  have k0 : k 0 = 1 := by
    have h1 := hk 0
    rw [zero_add, h0, sub_zero] at h1
    have h3 : (0 : ℝ) < k 0 := by
      have := hbot
      rw [h1] at this
      exact pos_of_mul_pos_left this h2π.le
    have h4 : (k 0 : ℝ) ≤ 1 := by
      have := htop
      rw [h1] at this
      exact le_of_mul_le_mul_right (by rwa [one_mul]) h2π
    have h5 : 0 < k 0 := by exact_mod_cast h3
    have h6 : k 0 ≤ 1 := by exact_mod_cast h4
    omega
  have per : Function.Periodic (fun y => e y - y) (2 * π) := by
    intro y
    have h1 := hk y
    rw [kconst y, k0, Int.cast_one, one_mul] at h1
    show e (y + 2 * π) - (y + 2 * π) = e y - y
    linarith
  intro y n
  have h1 : e (y + n * (2 * π)) - (y + n * (2 * π)) = e y - y := per.int_mul n y
  linarith

/-- The outer datum over the edge is constant between its changes, and off them it is read inside one turn. -/
theorem bank_facts {e : ℝ → ℝ} (he : Continuous e) (hmono : StrictMono e)
    (B : Finset ℝ) (bv : ℝ → ℝ) (hbv : ∀ x x', x ≤ x' → (∀ a ∈ B, a ∉ Ioc x x') → bv x' = bv x)
    (C : Finset ℝ) (hC0 : (0 : ℝ) ∈ C)
    (hC : ∀ t ∈ Ico (0 : ℝ) (2 * π), e t ∈ B → t ∈ C) :
    let v : ℝ → ℝ := fun u => u - 2 * π * (⌊u / (2 * π)⌋ : ℤ)
    let Ch : Set ℝ := {u | v u ∈ C}
    (∀ R, (Ch ∩ Icc (-R) R).Finite) ∧
    (∀ y y', (∀ z ∈ uIcc y y', z ∉ Ch) → ⌊y' / (2 * π)⌋ = ⌊y / (2 * π)⌋ ∧ bv (e (v y')) = bv (e (v y))) ∧
    (∀ u ∉ Ch, v u ∈ Ioo 0 (2 * π)) := by
  intro v Ch
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have vmem : ∀ u, v u ∈ Ico 0 (2 * π) := by
    intro u
    have h1 := Int.floor_le (u / (2 * π))
    have h2 := Int.lt_floor_add_one (u / (2 * π))
    rw [le_div_iff₀ h2π] at h1
    rw [div_lt_iff₀ h2π] at h2
    constructor
    · show 0 ≤ u - 2 * π * _
      nlinarith
    · show u - 2 * π * _ < 2 * π
      nlinarith
  have vshift : ∀ t ∈ Ico (0 : ℝ) (2 * π), ∀ n : ℤ, v (t + 2 * π * n) = t := by
    intro t ht n
    have : ⌊(t + 2 * π * n) / (2 * π)⌋ = n := by
      rw [Int.floor_eq_iff, le_div_iff₀ h2π, div_lt_iff₀ h2π]
      constructor <;> nlinarith [ht.1, ht.2]
    show t + 2 * π * n - 2 * π * (⌊(t + 2 * π * n) / (2 * π)⌋ : ℤ) = t
    rw [this]
    ring
  refine ⟨fun R => ?_, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt ((R + 2 * π) / (2 * π))
    have hfin : (⋃ n ∈ Finset.Icc (-(N : ℤ)) N, (fun t => t + 2 * π * (n : ℝ)) '' (C : Set ℝ)).Finite :=
      (Finset.finite_toSet _).biUnion fun n _ => C.finite_toSet.image _
    refine hfin.subset ?_
    rintro u ⟨hu, hR⟩
    rw [div_lt_iff₀ h2π] at hN
    have hm := vmem u
    have eu : u = v u + 2 * π * (⌊u / (2 * π)⌋ : ℤ) := by simp only [v]; ring
    have h1 : (⌊u / (2 * π)⌋ : ℝ) < N := by
      have : 2 * π * (⌊u / (2 * π)⌋ : ℝ) < 2 * π * N := by linarith [hR.2, hm.1, Real.pi_pos]
      exact lt_of_mul_lt_mul_left this h2π.le
    have h2 : -(N : ℝ) < (⌊u / (2 * π)⌋ : ℝ) := by
      have : 2 * π * (-(N : ℝ)) < 2 * π * (⌊u / (2 * π)⌋ : ℝ) := by
        linarith [hR.1, hm.2, Real.pi_pos]
      exact lt_of_mul_lt_mul_left this h2π.le
    refine mem_biUnion (x := ⌊u / (2 * π)⌋) (Finset.mem_Icc.2 ⟨?_, ?_⟩) ⟨v u, hu, eu.symm⟩
    · have : -(N : ℤ) < ⌊u / (2 * π)⌋ := by exact_mod_cast h2
      omega
    · have : ⌊u / (2 * π)⌋ < (N : ℤ) := by exact_mod_cast h1
      omega
  · have main : ∀ y y', y ≤ y' → (∀ z ∈ Icc y y', z ∉ Ch) →
        ⌊y' / (2 * π)⌋ = ⌊y / (2 * π)⌋ ∧ bv (e (v y')) = bv (e (v y)) := by
      intro y y' hle hz
      have fl : ⌊y' / (2 * π)⌋ = ⌊y / (2 * π)⌋ := by
        refine le_antisymm (not_lt.1 fun hlt => ?_) (Int.floor_mono (by gcongr))
        set n := ⌊y' / (2 * π)⌋ with hn
        have h1 : y < 2 * π * n := by
          have := (Int.floor_lt.1 hlt)
          rw [div_lt_iff₀ h2π] at this
          linarith
        have h2 : 2 * π * n ≤ y' := by
          have := Int.floor_le (y' / (2 * π))
          rw [le_div_iff₀ h2π] at this
          linarith
        refine hz _ ⟨h1.le, h2⟩ ?_
        show v (2 * π * n) ∈ C
        rw [show v (2 * π * n) = 0 by simpa using vshift 0 ⟨le_rfl, h2π⟩ n]
        exact hC0
      refine ⟨fl, ?_⟩
      have vle : v y ≤ v y' := by
        show y - 2 * π * _ ≤ y' - 2 * π * _
        rw [fl]
        linarith
      refine hbv _ _ (hmono.monotone vle) fun a ha h => ?_
      obtain ⟨t, ht, et⟩ := intermediate_value_Icc vle he.continuousOn ⟨h.1.le, h.2⟩
      have tm : t ∈ Ico (0 : ℝ) (2 * π) := ⟨(vmem y).1.trans ht.1, ht.2.trans_lt (vmem y').2⟩
      set n := ⌊y / (2 * π)⌋ with hn
      have e1 : v y = y - 2 * π * n := rfl
      have e2 : v y' = y' - 2 * π * n := by
        show y' - 2 * π * _ = _
        rw [fl]
      refine hz (t + 2 * π * n) ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
      show v (t + 2 * π * n) ∈ C
      rw [vshift t tm n]
      exact hC t tm (et ▸ ha)
    intro y y' hz
    rcases le_total y y' with h | h
    · exact main y y' h (by rwa [uIcc_of_le h] at hz)
    · have := main y' y h (by rwa [uIcc_of_ge h] at hz)
      exact ⟨this.1.symm, this.2.symm⟩
  · intro u hu
    refine ⟨lt_of_le_of_ne (vmem u).1 fun h => hu ?_, (vmem u).2⟩
    show v u ∈ C
    rw [← h]
    exact hC0

/-- A segment of the left edge stays in the closure of the chamber which contains its first point in its closure,
as long as it does not meet the two lines inside the strip. -/
theorem edge_segment_closure {m : ℝ} (hm : 0 < m) {K : Set ℂ} (hK : IsClosed K) {S D : Set Sph}
    (hS : pt '' ({z : ℂ | z.re ∈ Ioo 0 m} \ K) ⊆ S) (hSs : S ⊆ pt '' {z : ℂ | z.re ∈ Ioo 0 m})
    (hD : ∃ z ∈ S, D = connectedComponentIn S z) {a y : ℝ}
    (hseg : ∀ t ∈ uIcc a y, (t : ℂ) * Complex.I ∉ K)
    (ha : pt ((a : ℂ) * Complex.I) ∈ closure D) : pt ((y : ℂ) * Complex.I) ∈ closure D := by
  set L : Set ℂ := (fun t : ℝ => (t : ℂ) * Complex.I) '' uIcc a y with hL
  have Lc : IsCompact L := isCompact_uIcc.image (by fun_prop)
  have LK : L ⊆ Kᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hseg t ht
  obtain ⟨δ, hδ, hsub⟩ := Lc.exists_thickening_subset_open hK.isOpen_compl LK
  set W : Set ℂ := thickening (min δ m) L ∩ {z | 0 < z.re} with hW
  have Lconv : Convex ℝ L := by
    have : L = (LinearMap.toSpanSingleton ℝ ℂ Complex.I) '' uIcc a y := by
      rw [hL]
      refine image_congr fun t _ => ?_
      rw [LinearMap.toSpanSingleton_apply, Complex.real_smul]
    rw [this]
    exact (convex_uIcc a y).linear_image _
  have Wconv : Convex ℝ W := (Lconv.thickening _).inter (convex_halfSpace_re_gt 0)
  have Lre : ∀ z ∈ L, z.re = 0 := by
    rintro _ ⟨t, _, rfl⟩
    simp
  have Wsub : W ⊆ {z : ℂ | z.re ∈ Ioo 0 m} \ K := by
    rintro z ⟨hz, h0⟩
    obtain ⟨x, hx, hd⟩ := mem_thickening_iff.1 hz
    refine ⟨⟨h0, ?_⟩, hsub (thickening_mono (min_le_left _ _) _ hz)⟩
    have h1 : |z.re - x.re| < m := by
      refine lt_of_le_of_lt ?_ (hd.trans_le (min_le_right _ _))
      rw [dist_eq_norm, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    rw [Lre x hx, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  have WS : pt '' W ⊆ S := (image_mono Wsub).trans hS
  have Wpc : IsPreconnected (pt '' W) := Wconv.isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hmin : 0 < min δ m := lt_min hδ hm
  have near : ∀ t ∈ uIcc a y, ∀ r, 0 < r → r ≤ min δ m → ∃ w ∈ W, dist w ((t : ℂ) * Complex.I) < r := by
    intro t ht r hr hle
    refine ⟨(t : ℂ) * Complex.I + (r / 2 : ℝ), ⟨?_, ?_⟩, ?_⟩
    · refine mem_thickening_iff.2 ⟨(t : ℂ) * Complex.I, ⟨t, ht, rfl⟩, ?_⟩
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · show 0 < ((t : ℂ) * Complex.I + (r / 2 : ℝ)).re
      simp [hr]
    · rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have emb : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  have meet : (pt '' W ∩ D).Nonempty := by
    have hn : pt '' ball ((a : ℂ) * Complex.I) (min δ m) ∈ 𝓝 (pt ((a : ℂ) * Complex.I)) :=
      (emb.isOpenMap _ isOpen_ball).mem_nhds ⟨_, mem_ball_self hmin, rfl⟩
    obtain ⟨x, ⟨w, hw, rfl⟩, hxD⟩ := mem_closure_iff_nhds.1 ha _ hn
    obtain ⟨z, _, rfl⟩ := hD
    have hxS := connectedComponentIn_subset _ _ hxD
    have ws : w.re ∈ Ioo 0 m := by
      obtain ⟨p, hp, ep⟩ := hSs hxS
      exact OnePoint.coe_injective ep ▸ hp
    exact ⟨pt w, ⟨w, ⟨mem_thickening_iff.2 ⟨_, ⟨a, left_mem_uIcc, rfl⟩, hw⟩, ws.1⟩, rfl⟩, hxD⟩
  have WD : pt '' W ⊆ D := by
    obtain ⟨x, hxW, hxD⟩ := meet
    obtain ⟨z, _, rfl⟩ := hD
    have h := Wpc.subset_connectedComponentIn hxW WS
    rwa [← connectedComponentIn_eq hxD] at h
  refine closure_mono WD ?_
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  have h1 : pt ⁻¹' V ∈ 𝓝 ((y : ℂ) * Complex.I) := emb.continuous.continuousAt.preimage_mem_nhds hV
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨w, hw, hd⟩ := near y right_mem_uIcc (min r (min δ m)) (lt_min hr hmin) (min_le_right _ _)
  exact ⟨pt w, hb (mem_ball.2 (hd.trans_le (min_le_left _ _))), ⟨w, hw, rfl⟩⟩

end IGBlueprint.Lib.N78_2Sits

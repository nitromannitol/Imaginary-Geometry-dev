import IGBlueprint.Lib.N79_1DlvLft

/-!
# Node 79.1, line 2 of a grown cut: the rest of line 1, read by the closed map

`RemainderFull` gives the rest of the landed line 1 of `I` as a line of `J` on the surface (`phys`). `rest_of_phys`: then it is its image under the closed reading map.
The two lifts differ by a whole number of turns at a dense set of times, so always by the same number, and at the outer edge they agree.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Dlv

open IGBlueprint
open IGBlueprint.Root79Tail (Grown Closes closedStrip)
open IGBlueprint.Root79Transport (phys)
open IGBlueprint.Lib.N79_1Dln (run_cont)
open IGBlueprint.Lib.N79_1RulMov (i0 i1)
open IGBlueprint.Lib.N79_1RingEdge (τ)

variable {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

theorem cont_look (hI : I.marked) : ContinuousOn (fun q => I.logPoint (value q)) (lid I) := by
  rw [lid_eq I hI.2.2.2.1]
  rintro q ⟨z, hz, rfl⟩
  show Tendsto (fun q => I.logPoint (value q)) (𝓝[pt '' closedStrip I.modulus] (pt z)) (𝓝 (I.logPoint z))
  rw [show 𝓝[pt '' closedStrip I.modulus] (pt z) = map pt (𝓝[closedStrip I.modulus] z) from OnePoint.nhdsWithin_coe_image _ _, tendsto_map'_iff]
  exact (QGrow.strip_facts I hI).cont z hz

theorem value_cont {X : Curve} (h : X.trace ⊆ lid I) (mI : 0 < I.modulus) : ContinuousOn (fun t => value (X.run t)) (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, X.run t = pt (value (X.run t)) := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, X.run t = pt (value (X.run t)) := fun t ht => by
    have h2 := h ⟨t, ht, rfl⟩
    rw [lid_eq I mI] at h2
    obtain ⟨z, -, e⟩ := h2
    rw [← e]; rfl
  refine ⟨fun t ht => (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 ?_, h1⟩
  have h2 : Tendsto X.run (𝓝[Icc 0 1] t) (𝓝 (X.run t)) := (run_cont X).continuousOn t ht
  rw [h1 t ht] at h2
  exact h2.congr' (eventually_mem_nhdsWithin.mono fun s hs => h1 s hs)

/-- Two points of the open strip with the same place on the surface which are near each other are equal. -/
theorem near_eq (hI : I.marked) {z z' : ℂ} (h : z ∈ I.openStrip) (h' : z' ∈ I.openStrip) (e : I.logPoint z = I.logPoint z') :
    ∃ n : ℤ, z' = z + n * τ := ((QGrow.strip_facts I hI).inj z h z' h').1 (congrArg value e)

/-- **A line is constant on the surface on no interval.** -/
theorem surface_moves (hI : I.marked) {X : Curve} (hX : X.Simple) (ht : X.trace ⊆ lid I) (off : ∀ t ∈ Ico (0 : ℝ) 1, X.run t ∉ I.oneEdge)
    (thin : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, X.run r ∉ I.base) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Icc a b, I.logPoint (value (X.run c)) ≠ I.logPoint (value (X.run a)) := by
  by_contra hcon
  push Not at hcon
  have mI : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨vc, ve⟩ := value_cont ht mI
  have ins : ∀ r ∈ Ioo a b, X.run r ∉ I.base → value (X.run r) ∈ I.openStrip := fun r hr h1 => by
    rcases ht ⟨r, ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩, rfl⟩ with (⟨z, hz, e⟩ | h2) | h2
    · rw [← e]; exact hz
    · exact absurd h2 h1
    · exact absurd h2 (off r ⟨ha.trans hr.1.le, hr.2.trans_le hb⟩)
  obtain ⟨r, hr, hrb⟩ := thin a b ha hab hb
  have r1 : r ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩
  have hrs := ins r hr hrb
  have hO : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  have ev : ∀ᶠ s in 𝓝[Icc 0 1] r, value (X.run s) ∈ I.openStrip ∧ dist (value (X.run s)) (value (X.run r)) < 1 :=
    ((vc r r1).eventually (hO.mem_nhds hrs)).and ((vc r r1).eventually (Metric.ball_mem_nhds _ one_pos))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 ev
  obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min hr.2 (by linarith : r < r + ε))
  have hsb : s ∈ Ioo a b := ⟨hr.1.trans hs1, hs2.trans_le (min_le_left _ _)⟩
  have s1 : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hsb.1.le, hsb.2.le.trans hb⟩
  obtain ⟨k1, k2⟩ := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hs1)]; linarith [hs2.trans_le (min_le_right _ _)], s1⟩
  obtain ⟨n, hn⟩ := near_eq hI hrs k1 ((hcon r ⟨hr.1.le, hr.2.le⟩).trans (hcon s ⟨hsb.1.le, hsb.2.le⟩).symm)
  have hn0 : n = 0 := by
    by_contra h0
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [hn, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_intCast] at k2
    have h2 : (1 : ℝ) ≤ ‖τ‖ := by
      have : ‖τ‖ = 2 * π := by
        unfold N79_1RingEdge.τ
        simp [abs_of_pos Real.pi_pos]
      rw [this]; linarith [Real.pi_gt_three]
    nlinarith [norm_nonneg τ]
  rw [hn0] at hn
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  have := hX s1 r1 (by rw [ve s s1, ve r r1, hn])
  exact hs1.ne' this

/-- **The rest of line 1, read by the closed map.** -/
theorem rest_of_phys (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) {B C : Curve} {T₀ : ℝ} (hT : T₀ ∈ Ico (0 : ℝ) 1)
    (hB : B.Simple) (tB : B.trace ⊆ lid I) (oB : ∀ t ∈ Ico (0 : ℝ) 1, B.run t ∉ I.oneEdge)
    (thB : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, B.run r ∉ I.base)
    (hC : C.Simple) (tC : C.trace ⊆ lid J) (oC : ∀ t ∈ Ico (0 : ℝ) 1, C.run t ∉ J.oneEdge)
    (thC : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, C.run r ∉ J.base)
    (hfin : C.finish ∈ J.oneEdge) (e : phys J C = phys I (B.part T₀ 1)) (lim : Tendsto Φ (𝓝[J.openStrip] (value C.finish)) (𝓝 (value B.finish))) :
    B.part T₀ 1 = C.map (read Φc) := by
  have mI : 0 < I.modulus := g.markI.2.2.2.1
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have d : 0 < 1 - T₀ := sub_pos.2 hT.2
  have am : ∀ s ∈ Icc (0 : ℝ) 1, T₀ + (1 - T₀) * s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨by nlinarith [hs.1, hT.1], by nlinarith [hs.2]⟩
  -- the two lifts, as paths
  set x : ℝ → Sph := fun s => B.run (T₀ + (1 - T₀) * s) with hx
  set y : ℝ → Sph := fun s => read Φc (C.run s) with hy
  have xc : ContinuousOn x (Icc 0 1) := ((run_cont B).comp (by fun_prop)).continuousOn
  have xl : ∀ s ∈ Icc (0 : ℝ) 1, x s ∈ lid I := fun s hs => tB ⟨_, am s hs, rfl⟩
  have Cl : ∀ s ∈ Icc (0 : ℝ) 1, value (C.run s) ∈ closedStrip J.modulus := fun s hs => by
    have h2 := tC ⟨s, hs, rfl⟩
    rw [lid_eq J mJ] at h2
    obtain ⟨z, hz, h3⟩ := h2
    rw [← h3]; exact hz
  have yc : ContinuousOn y (Icc 0 1) := (cont_lid hc mJ).comp (run_cont C).continuousOn fun s hs => tC ⟨s, hs, rfl⟩
  have yl : ∀ s ∈ Icc (0 : ℝ) 1, y s ∈ lid I := fun s hs => by rw [lid_eq I mI]; exact ⟨_, hc.maps _ (Cl s hs), rfl⟩
  set Fx : ℝ → Sph := fun s => I.logPoint (value (x s)) with hFx
  set Fy : ℝ → Sph := fun s => J.logPoint (value (C.run s)) with hFy
  have Fxc : ContinuousOn Fx (Icc 0 1) := (cont_look g.markI).comp xc xl
  have Fyc : ContinuousOn Fy (Icc 0 1) := (cont_look g.markJ).comp (run_cont C).continuousOn fun s hs => tC ⟨s, hs, rfl⟩
  have eF : Curve.ofFun Fx = Curve.ofFun Fy := by
    have h1 : phys I (B.part T₀ 1) = Curve.ofFun Fx := N62_7Fin.map_ofFun xc Fxc
    rw [← h1, ← e]; rfl
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked Fxc
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked Fyc
  have ψs : StrictMonoOn ψ (Icc 0 1) := hψ.strict fun a b ha hab hb => surface_moves g.markJ hC tC oC thC ha hab hb
  have ex : ∀ u, ∃ v, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 ∧ ψ v = φ u := fun u => by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · obtain ⟨v, hv, h⟩ := hψ.surj (hφ.maps hu); exact ⟨v, fun _ => ⟨hv, h⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose v hv using ex
  have vk : N62_7Fin.Clk v := by
    refine ⟨fun a ha b hb h => ?_, fun u hu => (hv u hu).1, fun w hw => ?_⟩
    · refine (ψs.le_iff_le (hv a ha).1 (hv b hb).1).1 ?_
      rw [(hv a ha).2, (hv b hb).2]; exact hφ.mono ha hb h
    · obtain ⟨u, hu, h⟩ := hφ.surj (hψ.maps hw)
      exact ⟨u, hu, ψs.injOn (hv u hu).1 hw ((hv u hu).2.trans h)⟩
  have same : ∀ u ∈ Icc (0 : ℝ) 1, I.logPoint (value (x u)) = I.logPoint (value (y (v u))) := fun u hu => by
    have h1 := hφ.run u hu
    have h2 := hψ.run (v u) (hv u hu).1
    rw [(hv u hu).2, ← eF, h1] at h2
    have h3 : I.logPoint (Φc (value (C.run (v u)))) = J.logPoint (value (C.run (v u))) := hc.comm _ (Cl _ (hv u hu).1)
    exact h2.trans h3.symm
  -- the difference is a whole number of turns
  have vx : ContinuousOn (fun u => value (x u)) (Icc 0 1) ∧ ∀ u ∈ Icc (0 : ℝ) 1, x u = pt (value (x u)) := by
    obtain ⟨k1, k2⟩ := value_cont tB mI
    exact ⟨k1.comp (by fun_prop : Continuous fun s : ℝ => T₀ + (1 - T₀) * s).continuousOn am, fun u hu => k2 _ (am u hu)⟩
  have vy : ContinuousOn (fun u => value (y (v u))) (Icc 0 1) :=
    hc.cont.comp ((value_cont tC mJ).1.comp vk.cont vk.maps) fun u hu => Cl _ (hv u hu).1
  set D : ℝ → ℂ := fun u => value (x u) - value (y (v u)) with hD
  have Dc : ContinuousOn D (Icc 0 1) := vx.1.sub vy
  have turns : ∀ u ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, D u = n * τ := by
    have sI := QGrow.strip_facts I g.markI
    obtain ⟨-, inn, out, -⟩ := Root79Tail.disk_sides I g.markI
    have dense : ∀ u ∈ Ico (0 : ℝ) 1, x u ∉ I.base → ∃ n : ℤ, D u = n * τ := fun u hu hb => by
      have u1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
      have h1 : value (x u) ∈ I.openStrip := by
        rcases xl u u1 with (⟨z, hz, h⟩ | h) | h
        · rw [← h]; exact hz
        · exact absurd h hb
        · exact absurd h (oB _ ⟨(am u u1).1, by nlinarith [hu.2]⟩)
      have h2 : value (y (v u)) ∈ I.openStrip := by
        have hr : I.logPoint (value (y (v u))) ∈ I.region := same u u1 ▸ sI.mem _ h1
        rcases yl _ (hv u u1).1 with (⟨z, hz, h⟩ | ⟨z, hz, h⟩) | ⟨z, hz, h⟩
        · rw [← h]; exact hz
        · rw [← h] at hr
          exact absurd (sI.edge z hz) fun h3 => hr.2 fun h4 => connectedComponentIn_subset _ _ h4 h3
        · rw [← h] at hr; exact absurd hr.1 (out z hz)
      obtain ⟨n, hn⟩ := near_eq g.markI h2 h1 (same u u1).symm
      exact ⟨n, by show value (x u) - _ = _; rw [hn, add_sub_cancel_left]⟩
    have cl : IsClosed {z : ℂ | ∃ n : ℤ, z = n * τ} := by
      have h0 : {z : ℂ | ∃ n : ℤ, z = n * τ} = (fun z : ℂ => z / τ) ⁻¹' range ((↑) : ℤ → ℂ) := by
        have ht : τ ≠ 0 := by unfold N79_1RingEdge.τ; simp [Real.pi_ne_zero]
        ext z
        constructor
        · rintro ⟨n, rfl⟩; exact ⟨n, by field_simp⟩
        · rintro ⟨n, h⟩; exact ⟨n, by rw [h]; field_simp⟩
      rw [h0]
      have hr : range ((↑) : ℤ → ℂ) = ((↑) : ℝ → ℂ) '' range ((↑) : ℤ → ℝ) := by
        rw [← range_comp]; congr 1
      rw [hr]
      exact (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ Int.isClosedEmbedding_coe_real.isClosed_range).preimage (continuous_id.div_const _)
    intro u hu
    have h1 : u ∈ closure ({r | r ∈ Icc (0 : ℝ) 1 ∧ ∃ n : ℤ, D r = n * τ}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have grab : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ r ∈ Ioo a b, ∃ n : ℤ, D r = n * τ := fun a b ha hab hb => by
        obtain ⟨r, hr, hrb⟩ := thB (T₀ + (1 - T₀) * a) (T₀ + (1 - T₀) * b) (by nlinarith [hT.1]) (by nlinarith) (by nlinarith)
        have hs : (r - T₀) / (1 - T₀) ∈ Ioo a b := ⟨(lt_div_iff₀ d).2 (by linarith [hr.1]), (div_lt_iff₀ d).2 (by linarith [hr.2])⟩
        refine ⟨_, hs, dense _ ⟨ha.trans hs.1.le, hs.2.trans_le hb⟩ ?_⟩
        show B.run (T₀ + (1 - T₀) * ((r - T₀) / (1 - T₀))) ∉ _
        rw [mul_div_cancel₀ _ d.ne', add_sub_cancel]; exact hrb
      rcases hu.2.lt_or_eq with h1 | h1
      · obtain ⟨r, hr, hn⟩ := grab u (min 1 (u + ε)) hu.1 (lt_min h1 (by linarith)) (min_le_left _ _)
        refine ⟨r, ⟨⟨hu.1.trans hr.1.le, hr.2.le.trans (min_le_left _ _)⟩, hn⟩, ?_⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hr.1)]
        linarith [hr.2.trans_le (min_le_right _ _)]
      · subst h1
        obtain ⟨r, hr, hn⟩ := grab (max 0 (1 - ε)) 1 (le_max_left _ _) (max_lt one_pos (by linarith)) le_rfl
        refine ⟨r, ⟨⟨(le_max_left _ _).trans hr.1.le, hr.2.le⟩, hn⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr.2)]
        linarith [(le_max_right _ _).trans_lt hr.1]
    have h2 : IsClosed ({r | r ∈ Icc (0 : ℝ) 1 ∧ ∃ n : ℤ, D r = n * τ}) := Dc.preimage_isClosed_of_isClosed isClosed_Icc cl
    rw [h2.closure_eq] at h1
    exact h1.2
  -- it is zero at the end, so always
  have D1 : D 1 = 0 := by
    have h1 : v 1 = 1 := vk.one
    have h2 : value (x 1) = value B.finish := by show value (B.run (T₀ + (1 - T₀) * 1)) = value (B.run 1); rw [mul_one, add_sub_cancel]
    have h3 : Φc (value C.finish) = value B.finish := by
      have h4 := Root79Tail.closes_lim hc (Cl 1 i1)
      have h5 : (𝓝[J.openStrip] (value (C.run 1))).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        have hm : value (C.run 1) ∈ closure J.openStrip := by
          have hp : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
          rw [hp, ← Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re, closure_Ioo mJ.ne]
          exact Cl 1 i1
        exact hm
      exact tendsto_nhds_unique h4 lim
    show value (x 1) - value (y (v 1)) = 0
    rw [h1, h2, ← h3]; exact sub_self _
  have D0 : ∀ u ∈ Icc (0 : ℝ) 1, D u = 0 := by
    have ht : ‖τ‖ = 2 * π := by unfold N79_1RingEdge.τ; simp [abs_of_pos Real.pi_pos]
    have hcon : IsPreconnected (D '' Icc 0 1) := isPreconnected_Icc.image _ Dc
    have hdis : D '' Icc 0 1 ⊆ Metric.ball 0 1 ∪ (Metric.closedBall 0 1)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨n, hn⟩ := turns u hu
      by_cases h0 : n = 0
      · left; rw [hn, h0]; simp
      · right
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, hn, norm_mul, Complex.norm_intCast, ht]
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        nlinarith [Real.pi_gt_three]
    have hsub := hcon.subset_left_of_subset_union Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left Metric.ball_subset_closedBall) hdis ⟨D 1, ⟨1, i1, rfl⟩, by rw [D1]; simp⟩
    intro u hu
    obtain ⟨n, hn⟩ := turns u hu
    have h1 := hsub ⟨u, hu, rfl⟩
    by_contra h0
    have hn0 : n ≠ 0 := fun h => h0 (by rw [hn, h]; simp)
    rw [mem_ball_zero_iff, hn, norm_mul, Complex.norm_intCast, ht] at h1
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    nlinarith [Real.pi_gt_three]
  refine N62_7Fin.ofFun_reparam (f := x) (g := y) yc vk fun u hu => ?_
  have h1 : value (x u) = value (y (v u)) := sub_eq_zero.1 (D0 u hu)
  rw [vx.2 u hu, h1]; rfl

end IGBlueprint.Lib.N79_1Dlv

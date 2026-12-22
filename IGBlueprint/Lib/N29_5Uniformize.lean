import IGBlueprint.Lib.N29_5Orient
import IGBlueprint.Lib.N29_5Chart
import IGBlueprint.Lib.N29_5Jordan

/-!
# Node 29.5: every cell is a lens

The disk parametrization of a cell, composed with a half-plane chart sending `0` and `∞` to the
two pins, is the lens of the cell. The counterclockwise arc is the wall `a`, the other arc the
wall `c`.
-/

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1
open scoped Real

namespace IGBlueprint.Lib.N29_5
open IGBlueprint

variable {a b c : Passage} {u₁ u₂ v₁ v₂ : ℝ}

theorem cis_inj_of_lt {s t : ℝ} (hst : |s - t| < 2 * π) (h : cis s = cis t) : s = t := by
  unfold cis at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : s = t + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h2 : |(n : ℝ)| < 1 := by
    have h3 : s - t = n * (2 * π) := by linarith
    rw [h3, abs_mul, abs_of_pos Real.two_pi_pos] at hst
    exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 hst
  have h4 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.1 this
  rw [h1, h4, Int.cast_zero, zero_mul, add_zero]

theorem cis_toIcoMod (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    cis (toIcoMod Real.two_pi_pos t w.arg) = w := by
  have hcarg : cis w.arg = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw, ofReal_one, one_mul] at this
  conv_rhs => rw [← hcarg]
  rw [toIcoMod]
  unfold cis
  rw [show ((w.arg - toIcoDiv Real.two_pi_pos t w.arg • (2 * π) : ℝ) : ℂ) * I =
      (w.arg : ℂ) * I - (toIcoDiv Real.two_pi_pos t w.arg : ℂ) * (2 * π * I) by
    push_cast [zsmul_eq_mul]; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem unpack_pt {w : ℂ} (hw : w ∈ diamond) : unpack (pt w) = diaInv w := by
  have : pt w = packed (diaInv w) := by rw [packed_eq, dia_diaInv hw]
  rw [this, unpack_packed]

theorem uniformize (hs : StripData a b c) (ho : OrderedPins a b c)
    {U : Set ℂ} {x y : Sph} (he : Cell a c U x y) :
    ∃ l : Lens, l.incident a c ∧ points l.dom = U ∧ l.entry = x ∧ l.exit = y := by
  obtain ⟨hcomp, -, hxy, hpa, hpc, hda, -, hfr⟩ := he
  obtain ⟨u₁, u₂, v₁, v₂, e, rfl⟩ := exc_of_isComp hs ho hcomp
  have ha := properLine_of_line hs.1
  have hc := properLine_of_line hs.2.2.1
  obtain ⟨hopen, -, hbdd, -, hfrD⟩ := cell_props e hs ho
  have I01a : Icc v₁ v₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc e.v1.1 e.v2.2
  have I01c : Icc u₁ u₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc e.u1.1 e.u2.2
  have hvlt := e.vlt hs ho
  have hfr' : frontier (packed '' (dia ⁻¹' cell a c u₁ u₂ v₁ v₂)) =
      pt '' loop a c u₁ u₂ v₁ v₂ := by
    rw [packed_image e, (frontier_pt hopen hbdd).2, hfrD]
  -- the two ends of the cell are the pins of the excursion
  have hpa' := hpa
  have hpc' := hpc
  obtain ⟨hxa, hya, -⟩ := hpa
  obtain ⟨hxc, hyc, -⟩ := hpc
  have hxa' := hxa
  have hya' := hya
  rw [trace_line a ha] at hxa' hya'
  obtain ⟨_, ⟨s1, hs1, rfl⟩, rfl⟩ := hxa'
  obtain ⟨_, ⟨s2, hs2, rfl⟩, rfl⟩ := hya'
  have hxc' := hxc
  have hyc' := hyc
  rw [trace_line c hc] at hxc' hyc'
  obtain ⟨_, ⟨t1, ht1, rfl⟩, ex⟩ := hxc'
  obtain ⟨_, ⟨t2, ht2, rfl⟩, ey⟩ := hyc'
  have s12 : s1 < s2 := lt_of_le_of_ne ((precedes_line a ha hs1 hs2).1 hpa') fun h =>
    hxy (by rw [h])
  have t12 : t1 < t2 := by
    have h1 : c.packedLine.precedes (pt (phi c.pos t1)) (pt (phi c.pos t2)) := by
      rw [ex, ey]; exact hpc'
    exact lt_of_le_of_ne ((precedes_line c hc ht1 ht2).1 h1) fun h =>
      hxy (by rw [← ex, ← ey, h])
  have Ba := between_line a ha hs1 hs2 s12
  have Bc := between_line c hc ht1 ht2 t12
  rw [ex, ey] at Bc
  have pinj : Function.Injective pt := OnePoint.coe_injective
  have S1 : Icc s1 s2 ⊆ Icc v₁ v₂ := by
    rw [← closure_Ioo s12.ne]
    refine isClosed_Icc.closure_subset_iff.2 fun r hr => ?_
    have hr01 : r ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc hs1.1 hs2.2 (Ioo_subset_Icc_self hr)
    have hmem : pt (phi a.pos r) ∈ pt '' loop a c u₁ u₂ v₁ v₂ := by
      rw [← hfr', hfr]
      exact Or.inl (by
        rw [Ba.1]; exact mem_image_of_mem _ (mem_image_of_mem _ (Ioo_subset_Icc_self hr)))
    obtain ⟨z, hz, ez⟩ := hmem
    rw [pinj ez] at hz
    rcases hz with ⟨v, hv, ev⟩ | ⟨q, hq, eq⟩
    · rwa [← injOn_phi ha (I01a hv) hr01 ev]
    · have m1 : pt (phi a.pos r) ∈
          (a.packedLine.between (pt (phi a.pos s1)) (pt (phi a.pos s2))).openTrace := by
        rw [Ba.2]; exact mem_image_of_mem _ (mem_image_of_mem _ hr)
      have m2 : pt (phi a.pos r) ∈ c.packedLine.trace := by
        rw [trace_line c hc, ← eq]
        exact mem_image_of_mem _ (mem_image_of_mem _ (I01c hq))
      exact (Set.disjoint_left.1 hda m1 m2).elim
  have S2 : Icc v₁ v₂ ⊆ Icc s1 s2 := by
    rw [← closure_Ioo hvlt.ne]
    refine isClosed_Icc.closure_subset_iff.2 fun r hr => ?_
    have hr01 : r ∈ Icc (0 : ℝ) 1 := I01a (Ioo_subset_Icc_self hr)
    have hmem : pt (phi a.pos r) ∈ frontier (packed '' (dia ⁻¹' cell a c u₁ u₂ v₁ v₂)) := by
      rw [hfr']
      exact mem_image_of_mem _ (Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self hr)))
    rw [hfr] at hmem
    rcases hmem with h1 | h1
    · rw [Ba.1] at h1
      obtain ⟨_, ⟨s, hs', rfl⟩, es⟩ := h1
      have hs01 : s ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc hs1.1 hs2.2 hs'
      rwa [← injOn_phi ha hs01 hr01 (pinj es)]
    · rw [Bc.1] at h1
      obtain ⟨_, ⟨t, ht', rfl⟩, et⟩ := h1
      exact (e.mid_a hs ho hr
        ⟨t, Icc_subset_Icc ht1.1 ht2.2 ht', pinj et⟩).elim
  have es1 : s1 = v₁ := le_antisymm (S2 (left_mem_Icc.2 hvlt.le)).1 (S1 (left_mem_Icc.2 s12.le)).1
    |> fun h => by
      have h1 := (S2 (left_mem_Icc.2 hvlt.le)).1
      have h2 := (S1 (left_mem_Icc.2 s12.le)).1
      exact le_antisymm h1 h2
  have es2 : s2 = v₂ := le_antisymm (S1 (right_mem_Icc.2 s12.le)).2 (S2 (right_mem_Icc.2 hvlt.le)).2
  subst es1 es2
  have et1 : t1 = u₁ := injOn_phi hc ht1 e.u1 (pinj (ex.trans (congrArg pt e.e1)))
  have et2 : t2 = u₂ := injOn_phi hc ht2 e.u2 (pinj (ey.trans (congrArg pt e.e2)))
  subst et1 et2
  -- the disk parametrization and the angles of the pins
  obtain ⟨u, v, h, σ, P⟩ := exists_cellParam e hs ho
  have hcis : ∀ θ : ℝ, cis θ ∈ closedBall (0 : ℂ) 1 ∧ cis θ ∉ Metric.ball (0 : ℂ) 1 := by
    intro θ
    rw [mem_closedBall_zero_iff, mem_ball_zero_iff, norm_cis]
    exact ⟨le_rfl, lt_irrefl _⟩
  have onloop : ∀ w ∈ loop a c t1 t2 s1 s2, ∀ t : ℝ,
      ∃ θ ∈ Ico t (t + 2 * π), h (cis θ) = w := by
    intro w hw t
    have him : w ∈ h '' closedBall 0 1 := by rw [P.image_closed]; exact Or.inr hw
    obtain ⟨ζ, hζ, eζ⟩ := him
    have hζ1 : ‖ζ‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun hlt => ?_)
      have h1 : w ∈ cell a c t1 t2 s1 s2 := by
        rw [← P.image_open]
        exact ⟨ζ, mem_ball_zero_iff.2 hlt, eζ⟩
      rw [← hfrD, hopen.frontier_eq] at hw
      exact hw.2 h1
    exact ⟨_, toIcoMod_mem_Ico _ _ _, by rw [cis_toIcoMod t hζ1]; exact eζ⟩
  obtain ⟨θp, -, hp⟩ := onloop (phi a.pos s1)
    (Or.inl (mem_image_of_mem _ (left_mem_Icc.2 hvlt.le))) 0
  obtain ⟨θq, hqI, hq⟩ := onloop (phi a.pos s2)
    (Or.inl (mem_image_of_mem _ (right_mem_Icc.2 hvlt.le))) θp
  have hpq : θp < θq := by
    refine lt_of_le_of_ne hqI.1 fun h' => ?_
    rw [← h', hp] at hq
    exact hvlt.ne (injOn_phi ha e.v1 e.v2 hq)
  have heq : ∀ s t : ℝ, |s - t| < 2 * π → h (cis s) = h (cis t) → s = t := fun s t hst hh =>
    cis_inj_of_lt hst (P.inj (hcis s).1 (hcis t).1 hh)
  set α : ℝ := (θq - θp) / 2 with hαd
  have hα : α ∈ Ioo 0 π := ⟨by rw [hαd]; linarith, by rw [hαd]; linarith [hqI.2]⟩
  have hθq : θq = θp + 2 * α := by rw [hαd]; ring
  -- the two arcs of the circle are the two walls
  have orient := cell_orient e hs ho P hpq hqI.2 hp hq
  have hcisc : Continuous cis := by unfold cis; fun_prop
  have hcont : Continuous fun θ => h (cis θ) :=
    P.cont.comp_continuous hcisc fun θ => (hcis θ).1
  have injA : InjOn (phi a.pos) (Icc s1 s2) := (injOn_phi ha).mono I01a
  have mapA : MapsTo (fun θ => h (cis θ)) (Icc θp θq) (phi a.pos '' Icc s1 s2) := by
    intro θ hθ
    rcases hθ.1.eq_or_lt with h1 | h1
    · show h (cis θ) ∈ _
      rw [← h1, hp]; exact mem_image_of_mem _ (left_mem_Icc.2 hvlt.le)
    rcases hθ.2.eq_or_lt with h2 | h2
    · show h (cis θ) ∈ _
      rw [h2, hq]; exact mem_image_of_mem _ (right_mem_Icc.2 hvlt.le)
    exact image_mono Ioo_subset_Icc_self (orient θ ⟨h1, h2⟩)
  have A1 : (fun θ => h (cis θ)) '' Ioo θp θq = phi a.pos '' Ioo s1 s2 := by
    refine Subset.antisymm (image_subset_iff.2 orient) ?_
    rintro _ ⟨r, hr, rfl⟩
    set V : ℝ → ℝ := fun θ => Function.invFunOn (phi a.pos) (Icc s1 s2) (h (cis θ)) with hV
    have Vc : ContinuousOn V (Icc θp θq) :=
      (continuousOn_invFunOn_line isCompact_Icc (continuous_phi ha).continuousOn injA).comp
        hcont.continuousOn mapA
    have Vm : ∀ θ ∈ Icc θp θq, V θ ∈ Icc s1 s2 ∧ phi a.pos (V θ) = h (cis θ) := fun θ hθ =>
      ⟨Function.invFunOn_mem (mapA hθ), Function.invFunOn_eq (mapA hθ)⟩
    have Vp : V θp = s1 := injA (Vm _ (left_mem_Icc.2 hpq.le)).1 (left_mem_Icc.2 hvlt.le)
      ((Vm _ (left_mem_Icc.2 hpq.le)).2.trans hp)
    have Vq : V θq = s2 := injA (Vm _ (right_mem_Icc.2 hpq.le)).1 (right_mem_Icc.2 hvlt.le)
      ((Vm _ (right_mem_Icc.2 hpq.le)).2.trans hq)
    obtain ⟨θ, hθ, eθ⟩ := intermediate_value_Ioo hpq.le Vc (by rw [Vp, Vq]; exact hr)
    exact ⟨θ, hθ, by
      show h (cis θ) = _
      rw [← (Vm θ (Ioo_subset_Icc_self hθ)).2, eθ]⟩
  have A2 : (fun θ => h (cis θ)) '' Ioo θq (θp + 2 * π) = phi c.pos '' Ioo t1 t2 := by
    have onarc : ∀ r ∈ Icc s1 s2, ∃ t ∈ Icc θp θq, h (cis t) = phi a.pos r := by
      intro r hr
      rcases hr.1.eq_or_lt with h1 | h1
      · exact ⟨θp, left_mem_Icc.2 hpq.le, by rw [← h1]; exact hp⟩
      rcases hr.2.eq_or_lt with h2 | h2
      · exact ⟨θq, right_mem_Icc.2 hpq.le, by rw [h2]; exact hq⟩
      have : phi a.pos r ∈ (fun θ => h (cis θ)) '' Ioo θp θq := by
        rw [A1]; exact mem_image_of_mem _ ⟨h1, h2⟩
      obtain ⟨θ, hθ, eθ⟩ := this
      exact ⟨θ, Ioo_subset_Icc_self hθ, eθ⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨θ, hθ, rfl⟩
      have hl : h (cis θ) ∈ loop a c t1 t2 s1 s2 := by
        have h1 : h (cis θ) ∈ h '' closedBall 0 1 := mem_image_of_mem _ (hcis θ).1
        rw [P.image_closed] at h1
        refine h1.resolve_left fun h2 => ?_
        rw [← P.image_open] at h2
        obtain ⟨ζ, hζ, eζ⟩ := h2
        have := P.inj (ball_subset_closedBall hζ) (hcis θ).1 eζ
        exact (hcis θ).2 (this ▸ hζ)
      have notA : h (cis θ) ∉ phi a.pos '' Icc s1 s2 := by
        rintro ⟨r, hr, er⟩
        obtain ⟨t, ht, et⟩ := onarc r hr
        have h1 : θ = t := heq θ t (abs_lt.2 ⟨by linarith [hθ.1, ht.2, Real.two_pi_pos],
          by linarith [hθ.2, ht.1]⟩) (er.symm.trans et.symm)
        linarith [hθ.1, ht.2]
      obtain ⟨r, hr, er⟩ := hl.resolve_left notA
      refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun h' => ?_, lt_of_le_of_ne hr.2 fun h' => ?_⟩, er⟩
      · refine notA ⟨s1, left_mem_Icc.2 hvlt.le, ?_⟩
        rw [← er, ← h']; exact e.e1
      · refine notA ⟨s2, right_mem_Icc.2 hvlt.le, ?_⟩
        rw [← er, h']; exact e.e2
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨θ, hθ, eθ⟩ := onloop (phi c.pos r)
        (Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hr))) θp
      refine ⟨θ, ⟨lt_of_not_ge fun h1 => ?_, hθ.2⟩, eθ⟩
      have h2 := mapA ⟨hθ.1, h1⟩
      have h3 : h (cis θ) ∈ phi a.pos '' Icc 0 1 := image_mono I01a h2
      rw [eθ] at h3
      exact e.miss r hr h3
  -- the chart
  set M : Sph → ℂ := fun s => s.elim (cis (θp + 2 * α)) (mob θp α) with hM
  set chart : SphereMap := fun s => pt (h (M s)) with hchart
  have Mpt : ∀ z, M (pt z) = mob θp α z := fun z => rfl
  have Mpole : M pole = cis (θp + 2 * α) := rfl
  set D : Set ℂ := cell a c t1 t2 s1 s2 with hD
  have Dd : D ⊆ diamond := cell_diamond e
  set W : Set ℂ := dia ⁻¹' D with hW
  have Wopen : IsOpen W := hopen.preimage continuous_dia
  set dom : Window := ⟨W, Wopen⟩ with hdom
  have room : packed '' W = pt '' D := packed_image e
  have cl : closure half = insert pole (pt '' {z : ℂ | 0 ≤ z.im}) := closure_half
  have Mmaps : MapsTo M (closure half) (closedBall 0 1) := by
    intro s hs'
    rw [mem_closedBall_zero_iff]
    rw [cl] at hs'
    rcases hs' with rfl | ⟨z, hz, rfl⟩
    · rw [Mpole, norm_cis]
    · exact norm_mob_le hα hz
  have Mcont : ContinuousOn M (closure half) := by
    intro s hs'
    refine ContinuousAt.continuousWithinAt ?_
    rw [cl] at hs'
    rcases hs' with rfl | ⟨z, hz, rfl⟩
    · refine OnePoint.continuousAt_infty'.2 ?_
      show Tendsto (mob θp α) (coclosedCompact ℂ) (𝓝 (M OnePoint.infty))
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_mob
    · refine OnePoint.continuousAt_coe.2 ?_
      show ContinuousAt (mob θp α) z
      have : mob θp α = fun z => (cis (θp + 2 * α) * z + cis (θp + α)) / (z + cis α) := rfl
      rw [this]
      exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
        (continuousAt_id.add continuousAt_const) (mob_den hα hz)
  have Minj : InjOn M (closure half) := by
    intro s hs' s' hs'' hh
    rw [cl] at hs' hs''
    rcases hs' with rfl | ⟨z, hz, rfl⟩ <;> rcases hs'' with rfl | ⟨z', hz', rfl⟩
    · rfl
    · rw [Mpole, Mpt] at hh
      exact (mob_ne_top hα hz' hh.symm).elim
    · rw [Mpole, Mpt] at hh
      exact (mob_ne_top hα hz hh).elim
    · exact congrArg pt (mob_injOn hα hz hz' hh)
  have Msurj : SurjOn M (closure half) (closedBall 0 1) := by
    intro w hw
    rw [cl]
    by_cases h1 : w = cis (θp + 2 * α)
    · exact ⟨pole, Or.inl rfl, h1.symm⟩
    · exact ⟨pt (mobInv θp α w), Or.inr ⟨_, mobInv_im hα h1 (mem_closedBall_zero_iff.1 hw), rfl⟩,
        mob_mobInv hα h1⟩
  have inball : ∀ z ∈ H, mob θp α z ∈ Metric.ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (norm_mob_lt hα hz)
  have inD : ∀ z ∈ H, h (mob θp α z) ∈ D := fun z hz => by
    rw [hD, ← P.image_open]; exact mem_image_of_mem _ (inball z hz)
  have Hle : ∀ z ∈ H, (0 : ℝ) ≤ z.im := fun z (hz : 0 < z.im) => hz.le
  set F : SphereMap := pt ∘ unpack ∘ chart with hF
  set T : ℂ → ℂ := fun z => diaInv (h (mob θp α z)) with hT
  have FT : ∀ z, h (mob θp α z) ∈ diamond → F (pt z) = pt (T z) := by
    intro z hz
    show pt (unpack (pt (h (mob θp α z)))) = _
    rw [unpack_pt hz]
  have Tdiff : DifferentiableOn ℂ T H := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w => diaInv (h w)) (mob θp α z) :=
      P.hol.differentiableAt (isOpen_ball.mem_nhds (inball z hz))
    have h2 : DifferentiableAt ℂ (mob θp α) z := by
      have : mob θp α = fun z => (cis (θp + 2 * α) * z + cis (θp + α)) / (z + cis α) := rfl
      rw [this]
      exact (((differentiableAt_const _).mul differentiableAt_id).add
        (differentiableAt_const _)).div (differentiableAt_id.add (differentiableAt_const _))
        (mob_den hα (Hle z hz))
    exact (h1.comp z h2).differentiableWithinAt
  have FTev : ∀ z ∈ H, (F ∘ pt) =ᶠ[𝓝 z] fun w => pt (T w) := by
    intro z hz
    filter_upwards [isOpen_H'.mem_nhds hz] with w hw
    exact FT w (Dd (inD w hw))
  have valid1 : IsUniformization F half (onSphere dom) := by
    have hpc : Continuous pt := OnePoint.continuous_coe
    refine ⟨⟨OnePoint.isOpen_image_coe.2 isOpen_H', ?_⟩,
      ⟨OnePoint.isOpen_image_coe.2 Wopen, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · have h1 : IsConnected H := by
        refine ⟨⟨I, ?_⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
        show (0 : ℝ) < I.im
        rw [I_im]; exact one_pos
      exact h1.image _ hpc.continuousOn
    · have h1 : IsConnected W := by
        obtain ⟨z, hz, ez⟩ := hcomp
        have : W = connectedComponentIn (a.gapRegion c) z := ez
        rw [this]
        exact isConnected_connectedComponentIn_iff.2 hz
      exact h1.image _ hpc.continuousOn
    · rintro _ ⟨z, hz, rfl⟩
      rw [FT z (Dd (inD z hz))]
      refine mem_image_of_mem _ ?_
      show dia (T z) ∈ D
      rw [hT]
      show dia (diaInv (h (mob θp α z))) ∈ D
      rw [dia_diaInv (Dd (inD z hz))]
      exact inD z hz
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hh
      rw [FT z (Dd (inD z hz)), FT z' (Dd (inD z' hz'))] at hh
      have h1 : diaInv (h (mob θp α z)) = diaInv (h (mob θp α z')) := OnePoint.coe_injective hh
      have h2 := congrArg dia h1
      rw [dia_diaInv (Dd (inD z hz)), dia_diaInv (Dd (inD z' hz'))] at h2
      have h3 := P.inj (ball_subset_closedBall (inball z hz))
        (ball_subset_closedBall (inball z' hz')) h2
      rw [mob_injOn hα (Hle z hz) (Hle z' hz') h3]
    · rintro _ ⟨ζ, hζ, rfl⟩
      have h1 : dia ζ ∈ h '' Metric.ball 0 1 := by rw [P.image_open]; exact hζ
      obtain ⟨w, hw, ew⟩ := h1
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      have hne : w ≠ cis (θp + 2 * α) := fun h' => by
        rw [h', norm_cis] at hw1; exact lt_irrefl _ hw1
      have him := mobInv_im hα hne hw1.le
      have hm := mob_mobInv hα hne
      have him' : 0 < (mobInv θp α w).im := by
        refine lt_of_le_of_ne him fun h' => ?_
        have e1 : mobInv θp α w = ((mobInv θp α w).re : ℂ) :=
          Complex.ext (ofReal_re _).symm (by rw [ofReal_im]; exact h'.symm)
        have h2 := norm_mob_real (t := θp) hα (mobInv θp α w).re
        rw [← e1, hm] at h2
        exact hw1.ne h2
      refine ⟨pt (mobInv θp α w), mem_image_of_mem _ (show mobInv θp α w ∈ H from him'), ?_⟩
      have h3 : h (mob θp α (mobInv θp α w)) = dia ζ := by rw [hm, ew]
      rw [FT _ (by rw [h3]; exact dia_mem _)]
      show pt (diaInv (h (mob θp α (mobInv θp α w)))) = pt ζ
      rw [h3, diaInv_dia]
    · rintro _ ⟨z, hz, rfl⟩
      refine ContinuousAt.continuousWithinAt (OnePoint.continuousAt_coe.2 ?_)
      exact ((hpc.continuousAt.comp (Tdiff.differentiableAt
        (isOpen_H'.mem_nhds hz)).continuousAt)).congr (FTev z hz).symm
    · rintro z ⟨z', hz, ez⟩ -
      obtain rfl : z' = z := OnePoint.coe_injective ez
      have h1 : localCoord F =ᶠ[𝓝 z'] T := by
        filter_upwards [FTev z' hz] with w hw
        show value ((F ∘ pt) w) = T w
        rw [hw]; rfl
      exact (Tdiff.differentiableAt (isOpen_H'.mem_nhds hz)).congr_of_eventuallyEq h1
  have valid2 : MapsTo chart half (packed '' points dom) := by
    rintro _ ⟨z, hz, rfl⟩
    show pt (h (mob θp α z)) ∈ packed '' W
    rw [room]
    exact mem_image_of_mem _ (inD z hz)
  have valid3 : ContinuousOn chart (closure half) :=
    OnePoint.continuous_coe.comp_continuousOn (P.cont.comp Mcont Mmaps)
  have clroom : closure (packed '' points dom) =
      pt '' (D ∪ loop a c t1 t2 s1 s2) := by
    show closure (packed '' W) = _
    rw [room, (frontier_pt hopen hbdd).1, closure_eq_self_union_frontier, hfrD]
  have valid4 : BijOn chart (closure half) (closure (packed '' points dom)) := by
    rw [clroom]
    have hM' : BijOn M (closure half) (closedBall 0 1) := ⟨Mmaps, Minj, Msurj⟩
    have hh' : BijOn h (closedBall 0 1) (D ∪ loop a c t1 t2 s1 s2) := by
      rw [← P.image_closed]
      exact P.inj.bijOn_image
    have hp' : BijOn pt (D ∪ loop a c t1 t2 s1 s2) (pt '' (D ∪ loop a c t1 t2 s1 s2)) :=
      OnePoint.coe_injective.injOn.bijOn_image
    exact hp'.comp (hh'.comp hM')
  -- the divided differences
  have slot : closure H \ {0} = Slot := by
    rw [closure_H]
    ext z
    simp [Slot]
  have hxa1 : ∀ p ∈ Icc (0 : ℝ) 1, ∀ f : ℝ → ℂ, phi f p = -1 → p = 0 := by
    intro p hp' f hh
    rcases phi_cases f hp' with ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
    · exact h1
    · rw [h1] at hh; norm_num at hh
    · exact (neg_one_notMem_diamond (hh ▸ h1 ▸ dia_mem _)).elim
  have hxa2 : ∀ p ∈ Icc (0 : ℝ) 1, ∀ f : ℝ → ℂ, phi f p = 1 → p = 1 := by
    intro p hp' f hh
    rcases phi_cases f hp' with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · rw [h1] at hh; norm_num at hh
    · exact h1
    · exact (one_notMem_diamond (hh ▸ h1 ▸ dia_mem _)).elim
  have phi0 : ∀ f : ℝ → ℂ, phi f 0 = -1 := by
    intro f
    rcases phi_cases f (left_mem_Icc.2 zero_le_one) with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact (zero_ne_one h1).elim
    · exact (lt_irrefl _ h1.1).elim
  have phi1 : ∀ f : ℝ → ℂ, phi f 1 = 1 := by
    intro f
    rcases phi_cases f (right_mem_Icc.2 zero_le_one) with ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact (one_ne_zero h1).elim
    · exact h1
    · exact (lt_irrefl _ h1.2).elim
  have Sd : ∀ z ∈ Slot, h (mob θp α z) ∈ diamond := by
    rintro z ⟨hz, hz0⟩
    set w := mob θp α z with hw
    have hw1 : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (norm_mob_le hα hz)
    have hwp : w ≠ cis θp := fun h' => by
      rw [← mob_zero (t := θp) (α := α)] at h'
      exact hz0 (mob_injOn hα hz (show (0 : ℝ) ≤ (0 : ℂ).im by simp) h')
    have hwq : w ≠ cis θq := by rw [hθq]; exact mob_ne_top hα hz
    have h1 : h w ∈ h '' closedBall 0 1 := mem_image_of_mem _ hw1
    rw [P.image_closed] at h1
    rcases h1 with h1 | h1
    · exact Dd h1
    rcases (loop_mem_diamond_or e h1).1 with h2 | h2 | h2
    · exact h2
    · refine (hwp (P.inj hw1 (hcis θp).1 ?_)).elim
      rw [hp, h2]
      rcases h1 with ⟨q, hq', eq⟩ | ⟨q, hq', eq⟩
      · have h3 := hxa1 q (I01a hq') _ (eq.trans h2)
        have : s1 = 0 := le_antisymm (h3 ▸ hq'.1) e.v1.1
        rw [this, phi0]
      · have h3 := hxa1 q (I01c hq') _ (eq.trans h2)
        have : t1 = 0 := le_antisymm (h3 ▸ hq'.1) e.u1.1
        rw [e.e1, this, phi0]
    · have h2' : h w = 1 := h2
      refine (hwq (P.inj hw1 (hcis θq).1 ?_)).elim
      rw [hq, h2']
      rcases h1 with ⟨q, hq', eq⟩ | ⟨q, hq', eq⟩
      · have h3 := hxa2 q (I01a hq') _ (eq.trans h2')
        have : s2 = 1 := le_antisymm e.v2.2 (h3 ▸ hq'.2)
        rw [this, phi1]
      · have h3 := hxa2 q (I01c hq') _ (eq.trans h2')
        have : t2 = 1 := le_antisymm e.u2.2 (h3 ▸ hq'.2)
        rw [e.e2, this, phi1]
  have Sm : ∀ z ∈ Slot, mob θp α z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (norm_mob_le hα hz.1)
  have Tc : ContinuousOn T Slot := by
    have h1 : ContinuousOn (mob θp α) Slot := by
      intro z hz
      have : mob θp α = fun z => (cis (θp + 2 * α) * z + cis (θp + α)) / (z + cis α) := rfl
      rw [this]
      exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
        (continuousAt_id.add continuousAt_const) (mob_den hα hz.1)).continuousWithinAt
    exact continuousOn_diaInv.comp (P.cont.comp h1 Sm) Sd
  have Ti : InjOn T Slot := by
    intro z hz z' hz' hh
    have h1 := congrArg dia (show diaInv (h (mob θp α z)) = diaInv (h (mob θp α z')) from hh)
    rw [dia_diaInv (Sd z hz), dia_diaInv (Sd z' hz')] at h1
    exact mob_injOn hα hz.1 hz'.1 (P.inj (Sm z hz) (Sm z' hz') h1)
  obtain ⟨L, hL⟩ := exists_pairLift_slot Tc Ti Tdiff
  set l : Lens := ⟨dom, chart, L⟩ with hl
  have lift : ∀ z ∈ Slot, l.liftMap z = T z := by
    intro z hz
    show unpack (pt (h (mob θp α z))) = _
    rw [unpack_pt (Sd z hz)]
  have valid5 : PairLift (closure H \ {0}) l.liftMap L := by
    rw [slot]
    refine ⟨hL.1, fun z hz w hw hne => ?_⟩
    rw [lift z hz, lift w hw]
    exact hL.2 z hz w hw hne
  -- the walls
  have entry : l.entry = pt (phi a.pos s1) := by
    show pt (h (mob θp α 0)) = _
    rw [mob_zero, hp]
  have exit : l.exit = pt (phi a.pos s2) := by
    show pt (h (cis (θp + 2 * α))) = _
    rw [← hθq, hq]
  have right_ray : Side.right.physicalRay = pt '' (ofReal '' Ioi (0 : ℝ)) := by
    rw [image_image]
    unfold Side.physicalRay Side.ray Side.sign
    simp only [one_mul]
    rfl
  have left_ray : Side.left.physicalRay = pt '' (ofReal '' Iio (0 : ℝ)) := by
    rw [image_image]
    unfold Side.physicalRay Side.ray Side.sign
    simp only [neg_mul, one_mul, Left.neg_pos_iff]
    rfl
  have bankR : bank chart .right = pt '' (phi a.pos '' Ioo s1 s2) := by
    unfold bank
    rw [right_ray, ← A1, image_image, image_image, image_image]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨θ, hθ, eθ⟩ := mob_pos_arc (t := θp) hα hx
      rw [← hθq] at hθ
      refine ⟨θ, hθ, ?_⟩
      show pt (h (cis θ)) = pt (h (mob θp α x))
      rw [eθ]
    · rintro _ ⟨θ, hθ, rfl⟩
      rw [hθq] at hθ
      obtain ⟨x, hx, ex'⟩ := mob_arc_pos hα hθ
      refine ⟨x, hx, ?_⟩
      show pt (h (mob θp α x)) = pt (h (cis θ))
      rw [ex']
  have bankL : bank chart .left = pt '' (phi c.pos '' Ioo t1 t2) := by
    unfold bank
    rw [left_ray, ← A2, image_image, image_image, image_image]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨θ, hθ, eθ⟩ := mob_neg_arc (t := θp) hα hx
      rw [← hθq] at hθ
      refine ⟨θ, hθ, ?_⟩
      show pt (h (cis θ)) = pt (h (mob θp α x))
      rw [eθ]
    · rintro _ ⟨θ, hθ, rfl⟩
      rw [hθq] at hθ
      obtain ⟨x, hx, ex'⟩ := mob_arc_neg hα hθ
      refine ⟨x, hx, ?_⟩
      show pt (h (mob θp α x)) = pt (h (cis θ))
      rw [ex']
  refine ⟨l, ⟨⟨valid1, valid2, valid3, valid4, valid5⟩, hcomp, ?_⟩, rfl, entry, exit⟩
  refine ⟨by rw [entry, exit]; exact hpa', by rw [entry, exit]; exact hpc', ?_, ?_⟩
  · rw [entry, exit]
    exact Ba.2.trans bankR.symm
  · rw [entry, exit]
    exact Bc.2.trans bankL.symm

end IGBlueprint.Lib.N29_5

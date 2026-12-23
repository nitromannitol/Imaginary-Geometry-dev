import IGBlueprint.Lib.N50_2FinZNst
import IGBlueprint.Lib.N50_2FinZHit

/-!
# Node 50.2, step `LastStep`: small neighbourhoods of a fixed target

`nst_typ`: the filling encloses small neighbourhoods of the target of each clean host. `nst_ae`: it encloses small neighbourhoods of each fixed point `u`
of the half-plane, almost surely. The targets of hosts give one point `z₀`; a dilation gives the points with the argument of `z₀`; and for a
general `u` the branch to `u` is cut when `u` has this argument in the half-plane of the cut (49.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw Fit fld trv J)
open IGBlueprint.Lib.N32_3Fin (ctr)

variable {K : ℝ} {u v : ℂ}

/-- What is used of the filling at a point. -/
def Nsp (K : ℝ) (v : ℂ) (g : HField) : Prop := Nst (N36_2Fin.plainFill K g) v

/-- **One host**: the filling encloses small neighbourhoods of its target. -/
theorem nst_det {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} {e e' : ℂ → PlaneRay} (M : Mk d q L R a b) (G : Gen d.k q L R d.c e e') (h2K : 2 < d.k)
    (hc : d.clean) (S : Site d) : Nst (upF d) d.q := by
  obtain ⟨g, N⟩ : ∃ g, N36_2Fin.Lnk (upF d) d.inC (N36_2Fin.fw d.c d.z) (N36_2Fin.vis d.C d.z) g := by
    have := N36_2Fin.link M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)
    rw [M.z] at this; exact this
  have hf : Extended d.inC half (N36_2Fin.vis d.C d.z) := by
    have := (N36_2Fin.disk_data M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)).1
    rw [M.z] at this; exact this
  obtain ⟨h, h1, h2, h3⟩ := exists_homeo hf.1 (hf.2.mono subset_closure) (N36_2Fin.pole_vis d.z)
  have hsm := G.sm h2K M.sites.dy b
  rw [M.u] at hsm
  have m1 : ∀ r, d.c.η r = d.u → r = d.c.through d.u := fun r hr => by
    have := (N36_2Fin.eta_iff M.geo b r).1 (by rw [M.u]; exact hr)
    rwa [M.u] at this
  have hct : d.c.η (d.c.through d.u) = d.u := by
    have := (N36_2Fin.eta_iff M.geo b (d.c.through d.u)).2 (by rw [M.u])
    rwa [M.u] at this
  refine (hsm.nsc G.full.area.1 m1).nst N h1 h2 h3 (fun r hr => ?_) S.q_mem S.q_eq hct
  obtain ⟨w, hw, e⟩ := hr
  have h4 : w ∈ points (d.c.openSide d.z .right) := SphereTopology.isComp_subset ((M.right h2K).2.2 _ hc.2.1).2.2.1 hw
  have h5 := M.geo.future M.sites a
  rw [M.z] at h5
  rw [h5] at h4
  exact not_le.1 fun h => h4 ⟨r, h, (OnePoint.coe_injective e).symm⟩

/-- **The targets of the hosts.** -/
theorem nst_typ (I : Inp) (hK : narrow K) : ∀ z L R, Rays K z L R → Cln K z L R fun d => Nsp K d.q d.g := by
  intro z L R hR
  have hk := flw hK.1
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  have h2K := N48_1Fin.dual_wide hK
  have hb : ∀ i, ∀ᵐ h ∂N28_4Fin.plaw (N28_4Fin.sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l → trv (dual K) (z i) l h = N36_2Fin.plainFill K (fld (dual K) (z i) (L i) l h) :=
    fun i => N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i)
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hzw : z i = z j
  · refine ae_of_all _ fun h hc => absurd hc.1 ?_
    show ¬ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j)
    rw [hzw]; exact lt_irrefl _
  · obtain ⟨q, L', R', a, b, hq, hT, ha, hb', e1, e2, e3, e4⟩ := exists_pair hk hzw (hR.two i) (hR.two j)
    filter_upwards [gen_ae I.h343 I.h344 hk hq.dense hq.dy hT, siteStep I K z L R hK hR, hb i] with h ⟨e, e', G⟩ S t1 hc
    have M : Mk (hst K z L R h i j) q (L' · h) (R' · h) a b := by
      refine ⟨hq, G.geo, ha, hb', ?_, ?_⟩
      · show wls (L' a h) (R' a h) = _
        rw [e1, e2]; rfl
      · show wls (L' b h) (R' b h) = _
        rw [e3, e4]; rfl
    have h1 := nst_det M G h2K hc (S i j hc)
    have h3 : upF (hst K z L R h i j) = N36_2Fin.plainFill K (hst K z L R h i j).g := t1 _ ⟨hc.2.1, hc.2.2.1⟩
    rwa [h3] at h1

/-- One point of the half-plane. -/
theorem nst_one (I : Inp) (hK : narrow K) : ∃ z₀ ∈ H, ∀ᵐ g ∂J K, Nsp K z₀ g := by
  obtain ⟨z, hz, h⟩ := exStep I K (fun v => ∀ᵐ g ∂Word.bare.field K, Nsp K v g) hK (typStep I K (Nsp K) hK (nst_typ I hK))
  exact ⟨z 0, hz.1.1 (mem_range_self 0), h 0⟩

theorem sparse_ae (I : Inp) (hK : narrow K) : ∀ᵐ g ∂J K, N36_2Fin.Sparse (N36_2Fin.plainFill K g) ∧ (N36_2Fin.plainFill K g).trace = closure half := by
  filter_upwards [(N49_1Fin.sortStep (N49_1Fin.steps36 I.h342 I.h343 I.h344 I.h353) K hK).2, (N48_3Fin.fill_dev hK.1 I.h362).shape] with g h1 h2
  exact ⟨h1.2, h2.2.2.2.1⟩

/-- **A dilation.** -/
theorem nst_dil (I : Inp) (hK : narrow K) {s : ℝ} (hs : 0 < s) (hv : v ∈ H) (h : ∀ᵐ g ∂J K, Nsp K v g) : ∀ᵐ g ∂J K, Nsp K (s * v) g := by
  have hl := N36_2Fin.Scl.law_scale K hs
  have pull : ∀ {p : HField → Prop}, (∀ᵐ g ∂J K, p g) → ∀ᵐ g ∂J K, p (scaleField s g) := fun {p} hp => by
    rw [← hl.2] at hp; exact ae_of_ae_map hl.1.aemeasurable hp
  filter_upwards [pull h, pull (sparse_ae I hK), (N48_3Fin.fill_dev hK.1 I.h362).scale s hs] with g h1 h2 h3
  obtain ⟨e, he⟩ := N36_2Fin.Scl.clock hs h2.1
  rw [h3] at he
  have hd : ∀ z : ℂ, dilation s (pt z) = pt (s * z) := fun z => rfl
  have hb : BijOn (dilation s) half half := by
    refine ⟨?_, (N36_2Fin.Scl.inj_dil hs).injOn, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨s * z, N49_1Fin.smul_H hs hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨pt ((s⁻¹ : ℝ) * z), ⟨_, N49_1Fin.smul_H (inv_pos.2 hs) hz, rfl⟩, ?_⟩
      rw [hd]; congr 1
      push_cast; rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hs.ne')]
  obtain ⟨E, E1, E2, -⟩ := exists_homeo (f := dilation s) (V := half) ⟨N17_2Close.stripChart_id.1.1.1.1, N17_2Close.stripChart_id.1.1.1.1, hb,
    (N36_2Fin.Scl.cont_dil hs).continuousOn, fun z _ _ => (differentiableAt_id.const_mul (s : ℂ))⟩ (N36_2Fin.Scl.cont_dil hs).continuousOn
    (by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e)
  exact Nst.push (f := dilation s) e.strictMono he E E1 (by rw [E2]; exact ⟨v, hv, rfl⟩) (hd v) h1

/-- **The filling encloses small neighbourhoods of each fixed point.** -/
theorem nst_ae (I : Inp) (hK : narrow K) (hu : u ∈ H) : ∀ᵐ g ∂J K, Nsp K u g := by
  obtain ⟨z₀, hz, h0⟩ := nst_one I hK
  have pol : ∀ {z : ℂ}, z ∈ H → ∃ r > (0:ℝ), z = r * cis z.arg := fun {z} hz => by
    have h1 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0:ℝ) hz
    exact ⟨‖z‖, norm_pos_iff.2 h1, by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
      rfl⟩
  have ha0 := N49_1Fin.arg_mem hz
  obtain ⟨r, hr, er⟩ := pol hz
  have h1 : ∀ᵐ g ∂J K, Nsp K (cis z₀.arg) g := by
    have := nst_dil I hK (inv_pos.2 hr) hz h0
    have e : ((r⁻¹ : ℝ) : ℂ) * z₀ = cis z₀.arg := by
      conv_lhs => rw [er]
      push_cast; rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne')]
    rwa [e] at this
  have hc : cis z₀.arg ∈ H := by
    have e : cis z₀.arg = ((r⁻¹ : ℝ) : ℂ) * z₀ := by
      conv_rhs => rw [er]
      push_cast; rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne')]
    rw [e]; exact N49_1Fin.smul_H (inv_pos.2 hr) hz
  by_cases he : u.arg = z₀.arg
  · obtain ⟨s, hs, es⟩ := pol hu
    have := nst_dil I hK hs hc h1
    rwa [← he, ← es] at this
  · have hℓ : 2 * π - 2 * z₀.arg ∈ Ioo 0 (2 * π) := ⟨by linarith [ha0.2], by linarith [ha0.1]⟩
    have h49 := N49_1Fin.n49_1_of I.h342 I.h343 I.h344 I.h353
    filter_upwards [cut_ae h49 I.h353 hK hu hℓ (fun e => he (by linarith)) (h1.and (sparse_ae I hK)), sparse_ae I hK, N49_1Fin.fineStep I.h353 K hK u hu]
      with g ⟨c1, c2, c3, c4, c5⟩ h2 hF
    obtain ⟨b1, -, -, -, b5, b6, b7, b8⟩ := c2
    have hsub := (N49_1Fin.chartStep u _ (hitB K u _ g) hu hF b1).2.2.2.2.2.2
    have ev : (2 * π - (2 * π - 2 * z₀.arg)) / 2 = z₀.arg := by ring
    rw [ev] at c1
    refine Nst.block h2.1 c4 c5 b5 (fun h => ?_) b7 b8 hc (by rw [← c1]; exact b6) c3
    obtain ⟨z, -, e⟩ := hsub h
    exact OnePoint.coe_ne_infty _ e

end IGBlueprint.Lib.N50_2Fin.LastZ

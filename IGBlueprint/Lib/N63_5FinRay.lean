import IGBlueprint.Lib.N63_5FinExi
import IGBlueprint.Lib.N63_5FinBak

/-!
# Node 63.5: the rays from the second label of a clean host

`Rd d s`: the ray has an injective logarithm about its seed; it misses the open lower disk; after a visit of the closed upper disk it stays there up to
a visit of the closing point. `ray_ae`: this holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open IGBlueprint.Lib.N28_4Fin (Nice pos crv Ridge ck ck_strictMono ck_mem exists_ck run_ck sd plaw)
open IGBlueprint.Lib.N29_11Fin (line prj Alt)
open IGBlueprint.Lib.N32_1Fin (World pth alt_symm Lf Rt open_lf)
open IGBlueprint.Lib.N32_3Fin (disj_sides)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites sheet_pos)
open IGBlueprint.Lib.N50_2Fin (Mk hst Inp Every)
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {d : Host}

/-- **The ray from the second label.** -/
structure Rd (d : Host) (s : Side) : Prop where
  log : ∃ 𝓁 : ℝ → ℂ, ContinuousOn 𝓁 (Ioo 0 1) ∧ InjOn 𝓁 (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, (d.b.arm d.j s).run t = pt (Complex.exp (𝓁 t) + d.u)
  mis : Disjoint (d.b.arm d.j s).trace (onSphere (d.V.window d.u))
  exi : ∀ t ∈ Ioo (0 : ℝ) 1, (d.b.arm d.j s).run t ∈ closure (onSphere (d.C.window d.z)) →
    ∃ T ∈ Ico t 1, (∀ r ∈ Icc t T, (d.b.arm d.j s).run r ∈ closure (onSphere (d.C.window d.z))) ∧ (d.b.arm d.j s).run T = d.inC pole

/-- **The rays miss the open lower disk.** -/
theorem mis_of {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} (M : Mk d q L R a b) (eL : L b = d.b.ray d.j .right) (eR : R b = d.b.ray d.j .left)
    (h2K : 2 < d.k) (T : N50_2Fin.Site d) (s : Side) : Disjoint (d.b.arm d.j s).trace (onSphere (d.V.window d.u)) := by
  obtain ⟨E, E', W, F, hE, hE'⟩ := M.geo.world
  have hu : d.u ∈ range q := M.u ▸ mem_range_self b
  have DV : d.c.onDisks d.k (d.b.walls d.j) d.u .left := by
    have := M.geo.many h2K b .left
    rw [M.wu, M.u] at this; exact this
  obtain ⟨x, -, e⟩ := (DV.2.2 _ T.walls).2.2.1
  obtain ⟨δ, hδ⟩ := W.alt _ hu
  have h1 : points (d.V.window d.u) ⊆ Lf E E' δ d.u := by
    rw [e, ← (N32_3Fin.sideStep _ E E' _ W M.sites.dy _ _ F _ hu δ hδ).1]
    exact connectedComponentIn_subset _ _
  have h2 := N32_3Fin.tr_closure W hu hδ
  have h3 : Disjoint (N31_7Fin.tr (pth E d.u) d.u ∪ N31_7Fin.tr (pth E' d.u) d.u) (points (d.V.window d.u)) := by
    refine Disjoint.mono (h2.trans inter_subset_right) h1 ?_
    exact ((disj_sides W hu hδ).closure_right (open_lf W hu δ)).symm
  have key : ∀ {x : ℝ → ℂ}, Ridge x d.u → d.b.arm d.j s = crv x d.u → Disjoint (N31_7Fin.tr x d.u) (points (d.V.window d.u)) →
      Disjoint (d.b.arm d.j s).trace (onSphere (d.V.window d.u)) := fun {x} hx e h => by
    rw [e, N31_7Fin.trace_crv hx]
    refine disjoint_left.2 ?_
    rintro p (rfl | ⟨y, hy, rfl⟩) ⟨w, hw, e'⟩
    · exact OnePoint.coe_ne_infty _ e'
    · exact disjoint_left.1 h hy (OnePoint.coe_injective e' ▸ hw)
  cases s
  · refine key (W.sw.ridge hu) ?_ (h3.mono_left subset_union_right)
    obtain ⟨i, hi⟩ := hE' b
    show planeBranch d.u (d.b.ray d.j .left) = _
    rw [← eR, hi, M.u]; exact N48_1Fin.branch_eq (W.nR _ hu) _
  · refine key (W.ridge hu) ?_ (h3.mono_left subset_union_left)
    obtain ⟨i, hi⟩ := hE b
    show planeBranch d.u (d.b.ray d.j .right) = _
    rw [← eL, hi, M.u]; exact N48_1Fin.branch_eq (W.nL _ hu) _

/-- The clock of a ray is a homeomorphism. -/
theorem ck_inv {x : ℝ → ℂ} {z : ℂ} (h : Ridge x z) : ∃ κ : ℝ → ℝ, ContinuousOn κ (Ioo 0 1) ∧ InjOn κ (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ck h (κ t) = t := by
  let f : ℝ → Ioo (0 : ℝ) 1 := fun r => ⟨ck h r, ck_mem h r⟩
  have hf : StrictMono f := fun a b hab => ck_strictMono h hab
  have hs : Function.Surjective f := fun ⟨t, ht⟩ => by
    obtain ⟨r, hr⟩ := exists_ck h ht; exact ⟨r, Subtype.ext hr⟩
  let e := hf.orderIsoOfSurjective f hs
  have he : ∀ t : Ioo (0 : ℝ) 1, ck h (e.symm t) = t := fun t => congrArg Subtype.val (e.apply_symm_apply t)
  refine ⟨fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then e.symm ⟨t, ht⟩ else 0, ?_, fun a ha b hb hab => ?_, fun t ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine e.symm.continuous.congr fun t => ?_
    simp only [Set.domRestrict_apply, t.2, dite_true]
  · simp only [ha, hb, dite_true] at hab
    exact congrArg Subtype.val (e.symm.injective hab)
  · simp only [ht, dite_true]; exact he ⟨t, ht⟩

namespace Lg
variable {E E' : ℂ → PlaneRay} {S : Set ℂ} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} (G : Lg d E E' S δ A P s₀ s₁ t₀ t₁)
include G

/-- The logarithm of a ray about its seed. -/
theorem log_u (s : Side) : ∃ 𝓁 : ℝ → ℂ, Continuous 𝓁 ∧ Function.Injective 𝓁 ∧ ∀ r, Complex.exp (𝓁 r) + d.u = G.X s r := by
  have key : ∀ {e : ℂ → PlaneRay}, Nice (e d.u) → ∃ 𝓁 : ℝ → ℂ, Continuous 𝓁 ∧ Function.Injective 𝓁 ∧ ∀ r, Complex.exp (𝓁 r) + d.u = pth e d.u r :=
    fun {e} h => ⟨line (e d.u) 0, (N29_11Fin.properLine h 0).cont, (N29_11Fin.properLine h 0).inj, fun r => N31_6Fin.exp_line h 0 r⟩
  cases s
  · exact key (e := E') (G.W.nR _ G.hu)
  · exact key (e := E) (G.W.nL _ G.hu)

/-- **From a visit of the closed upper disk to the closing point.** -/
theorem exitB (s : Side) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : (d.b.arm d.j s).run t ∈ closure (onSphere (d.C.window d.z))) :
    ∃ T ∈ Ico t 1, (∀ r ∈ Icc t T, (d.b.arm d.j s).run r ∈ closure (onSphere (d.C.window d.z))) ∧ (d.b.arm d.j s).run T = d.inC pole := by
  obtain ⟨b, hb, he, hu, hd, hT⟩ := G.lift s
  obtain ⟨𝓁, l1, l2, l3⟩ := G.log_u s
  have hr := G.ridge s
  have run : ∀ r, (d.b.arm d.j s).run (ck hr r) = pt (Complex.exp (b r) + d.z) := fun r => by rw [G.arm_eq s, run_ck hr, he]
  obtain ⟨r₀, rfl⟩ := exists_ck hr ht
  rw [run] at h
  obtain ⟨α, hα, e⟩ : ∃ α ∈ pk ⁻¹' jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁), Complex.exp α + d.z = d.u := by
    obtain ⟨α, h1, h2⟩ := G.um
    exact ⟨α, G.dom ▸ h1, by rw [h2]; ring⟩
  obtain ⟨T, hT0, h1, h2⟩ := first_end G.H G.C G.s1_lt hb (G.back (hu _) (hd _) h) hu hd hT
  -- the later visit of the closing
  obtain ⟨T', hT', h3, h4⟩ : ∃ T' ≥ T, pk (b T') = lineArc A.pos s₁ ∧ ∀ r ∈ Icc T T', pk (b r) ∈ closure (jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁)) := by
    rcases h1 with h1 | h1
    · refine next_end G.H G.C hα (fun x hx y hy h => G.inj hx hy (congrArg (· + d.z) h)) (fun r h => ?_) (fun r h => ?_) hb hu hd l1 (fun r => ?_) l2
        G.s1_lt hT h1
      · refine G.W.neR _ G.hz _ G.hu G.ne.symm r ?_
        rw [← G.expA, h, e]
      · refine G.W.neL _ G.hz _ G.hu G.ne.symm r ?_
        rw [← G.expP, h, e]
      · linear_combination l3 r - he r + e
    · refine ⟨T, le_rfl, h1, fun r hrT => ?_⟩
      exact h2 r ⟨hT0.trans hrT.1, hrT.2⟩
  refine ⟨ck hr T', ⟨(ck_strictMono hr).monotone (hT0.trans hT'), (ck_mem hr T').2⟩, fun r hrT => ?_, ?_⟩
  · obtain ⟨ρ, rfl⟩ := exists_ck hr ⟨(ck_mem hr r₀).1.trans_le hrT.1, hrT.2.trans_lt (ck_mem hr T').2⟩
    rw [run]
    have h5 : r₀ ≤ ρ := (ck_strictMono hr).le_iff_le.1 hrT.1
    have h6 : ρ ≤ T' := (ck_strictMono hr).le_iff_le.1 hrT.2
    exact G.down ((le_total ρ T).elim (fun h => h2 ρ ⟨h5, h⟩) fun h => h4 ρ ⟨h, h6⟩)
  · rw [run]; exact G.ends.2 h3

theorem logArm (s : Side) : ∃ 𝓁 : ℝ → ℂ, ContinuousOn 𝓁 (Ioo 0 1) ∧ InjOn 𝓁 (Ioo 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, (d.b.arm d.j s).run t = pt (Complex.exp (𝓁 t) + d.u) := by
  obtain ⟨𝓁, l1, l2, l3⟩ := G.log_u s
  obtain ⟨κ, k1, k2, k3⟩ := ck_inv (G.ridge s)
  refine ⟨𝓁 ∘ κ, l1.comp_continuousOn k1, fun a ha b hb h => k2 ha hb (l2 h), fun t ht => ?_⟩
  conv_lhs => rw [← k3 t ht]
  rw [G.arm_eq s, run_ck, Function.comp_apply, l3]

end Lg

/-- **The rays from the second label**, almost surely. -/
theorem ray_ae (I : Inp) : Every fun d => ∀ s, Rd d s := by
  intro K z L R hK hR
  have hk := N36_2Fin.flw hK.1
  have h1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ i j, (hst K z L R h i j).clean →
      ∃ q L' R' a b, Mk (hst K z L R h i j) q L' R' a b ∧ L' b = L j h ∧ R' b = R j h := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hzw : z i = z j
    · refine ae_of_all _ fun h hc => absurd hc.1 ?_
      show ¬ (N32_3Fin.ctr (dual K) h).through (z i) < (N32_3Fin.ctr (dual K) h).through (z j)
      rw [hzw]; exact lt_irrefl _
    · obtain ⟨q, L', R', a, b, hq, hT, ha, hb, e1, e2, e3, e4⟩ := N50_2Fin.exists_pair hk hzw (hR.two i) (hR.two j)
      filter_upwards [N36_2Fin.geo_ae I.h343 I.h344 hk hq hT] with h G _
      refine ⟨q, fun i => L' i h, fun i => R' i h, a, b, ⟨hq, G, ha, hb, ?_, ?_⟩, congrFun e3 h, congrFun e4 h⟩
      · show wls (L' a h) (R' a h) = _
        rw [e1, e2]; rfl
      · show wls (L' b h) (R' b h) = _
        rw [e3, e4]; rfl
  filter_upwards [h1, N50_2Fin.siteStep I K z L R hK hR] with h a1 a2 i j hc s
  obtain ⟨q, L', R', a, b, M, e1, e2⟩ := a1 i j hc
  have h2K := N48_1Fin.dual_wide hK
  obtain ⟨E, E', S, δ, A, P, s₀, s₁, t₀, t₁, G⟩ := lg_of M e1 e2 h2K hc (a2 i j hc)
  exact ⟨G.logArm s, mis_of M e1 e2 h2K (a2 i j hc) s, fun t ht h => G.exitB s ht h⟩

end IGBlueprint.Lib.N63_5Fin

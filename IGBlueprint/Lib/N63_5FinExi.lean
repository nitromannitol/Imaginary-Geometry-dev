import IGBlueprint.Lib.N63_5FinExt

/-!
# Node 63.5: the rays from the second label leave the upper disk only at its ends

`Lg.exit`: after a visit of the closed upper disk the ray stays there up to a visit of the opening or of the closing of the disk. `exitStep`: this
holds almost surely for each clean host.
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
open IGBlueprint.Lib.N29_8Geo (il il_mem lt_il il_lt)
open IGBlueprint.Lib.N32_1Fin (World pth alt_symm)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites sheet_pos)
open IGBlueprint.Lib.N50_2Fin (Mk hst Inp Every Rays Cln)
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {d : Host}

namespace Lg
variable {E E' : ℂ → PlaneRay} {S : Set ℂ} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} (G : Lg d E E' S δ A P s₀ s₁ t₀ t₁)
include G

/-- The points of the closed cell are over the closed disk. -/
theorem down {v : ℂ} (h : pk v ∈ closure (jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁))) :
    pt (Complex.exp v + d.z) ∈ closure (onSphere (d.C.window d.z)) := by
  have h1 : pt (pk v) ∈ closure d.C.room := by
    rw [(N48_1Fin.ends_of G.H.la G.H.lc G.H.h1 G.val G.wal G.C G.dom).2.2]; exact ⟨_, h, rfl⟩
  obtain ⟨x, hx, ex⟩ := G.val.2.2.2.1.surjOn h1
  have h2 : d.inC x = pt (Complex.exp v + d.z) := by
    show d.C.chartAt d.z x = _
    rw [N50_2Fin.chart_cl G.val G.cpt d.z hx, ex, unpack_pk]
  rw [← h2]
  show _ ∈ closure (pt '' points (d.C.window d.z))
  rw [← N34_5FinPrj.img_window G.val]
  exact G.inC_cont.image_closure ⟨x, hx, rfl⟩

/-- The two ends of the cell are over the opening and the closing. -/
theorem ends {v : ℂ} : (pk v = lineArc A.pos s₀ → pt (Complex.exp v + d.z) = d.inC (pt 0)) ∧
    (pk v = lineArc A.pos s₁ → pt (Complex.exp v + d.z) = d.inC pole) := by
  obtain ⟨e0, e1, -⟩ := N48_1Fin.ends_of G.H.la G.H.lc G.H.h1 G.val G.wal G.C G.dom
  constructor
  · intro h
    show _ = d.C.chartAt d.z (pt 0)
    rw [N50_2Fin.chart_cl G.val G.cpt d.z (N8_2Fin.zero_mem), show d.C.chart (pt 0) = d.C.entry from rfl, e0, ← h, unpack_pk]
  · intro h
    show _ = d.C.chartAt d.z pole
    rw [N50_2Fin.chart_cl G.val G.cpt d.z N48_4Fin.pole_mem, show d.C.chart pole = d.C.exit from rfl, e1, ← h, unpack_pk]

theorem s1_lt : s₁ < 1 := by
  obtain ⟨-, e1, -⟩ := N48_1Fin.ends_of G.H.la G.H.lc G.H.h1 G.val G.wal G.C G.dom
  obtain ⟨e, -⟩ := N48_4Fin.lens_point G.val G.cpt N48_4Fin.pole_mem
  refine (mem_Ioo_of_Diam (f := A.pos) G.C.s1I ?_).2
  have h : pt (lineArc A.pos s₁) = pt (pk (unpack (d.C.chart pole))) := e1.symm.trans e.symm
  rw [OnePoint.coe_injective h]; exact pk_mem _

/-- The rays from the second label. -/
def X (_ : Lg d E E' S δ A P s₀ s₁ t₀ t₁) (s : Side) : ℝ → ℂ := pth (s.select E' E) d.u

theorem ridge (s : Side) : Ridge (G.X s) d.u := by
  cases s
  · exact G.W.sw.ridge G.hu
  · exact G.W.ridge G.hu

theorem arm_eq (s : Side) : d.b.arm d.j s = crv (G.X s) d.u := by
  cases s
  · exact G.aR
  · exact G.aL

/-- **The rays from the second label in the logarithmic plane of the first one.** -/
theorem lift (s : Side) : ∃ b : ℝ → ℂ, Continuous b ∧ (∀ r, Complex.exp (b r) + d.z = G.X s r) ∧ (∀ r, b r ∉ upSet P.pos) ∧
    (∀ r, b r ∉ downSet A.pos) ∧ Tendsto (Complex.re ∘ b) atTop atTop := by
  have hD : IsOpen (pk ⁻¹' jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁)) :=
    (InteractingSLE.WangWu.isOpen_jordanIn (G.H.jor G.C)).preimage continuous_pk
  obtain ⟨α, hα, e⟩ : ∃ α ∈ pk ⁻¹' jordanIn (loop A.pos P.pos s₀ s₁ t₀ t₁), Complex.exp α + d.z = d.u := by
    obtain ⟨α, h1, h2⟩ := G.um
    exact ⟨α, G.dom ▸ h1, by rw [h2]; ring⟩
  cases s
  · obtain ⟨b, -, h1, h2, -, h4, h5, h6⟩ := N48_4Fin.ray_dn (m := -δ) G.W.sw G.hu G.hz G.ne (alt_symm G.alt) hD
      (by rw [show -δ + 1 - (1 - δ) = 0 by ring, ← G.eA, ← G.eP]; exact G.gap) hα e
    rw [show -δ + 1 - (1 - δ) = 0 by ring, ← G.eP] at h5
    rw [← G.eA] at h4
    exact ⟨b, h1, fun r => congrFun h2 r, h5, h4, h6⟩
  · obtain ⟨b, -, h1, h2, -, h4, h5, h6⟩ := N48_4Fin.ray_up (m := -1) G.W G.hu G.hz G.ne G.alt hD
      (by rw [show -1 + 1 - δ = -δ by ring, show (-1 : ℤ) + 1 = 0 by ring, ← G.eA, ← G.eP]; exact G.gap) hα e
    rw [show (-1 : ℤ) + 1 = 0 by ring, ← G.eP] at h5
    rw [show -1 + 1 - δ = -δ by ring, ← G.eA] at h4
    exact ⟨b, h1, fun r => congrFun h2 r, h5, h4, h6⟩

/-- **The ray leaves the closed upper disk at its opening or at its closing.** -/
theorem exit (s : Side) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (h : (d.b.arm d.j s).run t ∈ closure (onSphere (d.C.window d.z))) :
    ∃ T ∈ Ico t 1, (∀ r ∈ Icc t T, (d.b.arm d.j s).run r ∈ closure (onSphere (d.C.window d.z))) ∧
      ((d.b.arm d.j s).run T = d.inC (pt 0) ∨ (d.b.arm d.j s).run T = d.inC pole) := by
  obtain ⟨b, hb, he, hu, hd, hT⟩ := G.lift s
  have hr := G.ridge s
  have run : ∀ r, (d.b.arm d.j s).run (ck hr r) = pt (Complex.exp (b r) + d.z) := fun r => by rw [G.arm_eq s, run_ck hr, he]
  obtain ⟨r₀, rfl⟩ := exists_ck hr ht
  rw [run] at h
  obtain ⟨T, hT0, h1, h2⟩ := first_end G.H G.C G.s1_lt hb (G.back (hu _) (hd _) h) hu hd hT
  refine ⟨ck hr T, ⟨(ck_strictMono hr).monotone hT0, (ck_mem hr T).2⟩, fun r hrT => ?_, ?_⟩
  · obtain ⟨ρ, rfl⟩ := exists_ck hr ⟨(ck_mem hr r₀).1.trans_le hrT.1, hrT.2.trans_lt (ck_mem hr T).2⟩
    rw [run]
    exact G.down (h2 ρ ⟨(ck_strictMono hr).le_iff_le.1 hrT.1, (ck_strictMono hr).le_iff_le.1 hrT.2⟩)
  · rw [run]
    exact h1.imp G.ends.1 G.ends.2

end Lg

/-- **The logarithmic plane exists**, almost surely. -/
theorem lg_ae (I : Inp) : Every fun d => ∃ E E' S δ A P s₀ s₁ t₀ t₁, Lg d E E' S δ A P s₀ s₁ t₀ t₁ := by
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
  filter_upwards [h1, N50_2Fin.siteStep I K z L R hK hR] with h a1 a2 i j hc
  obtain ⟨q, L', R', a, b, M, e1, e2⟩ := a1 i j hc
  exact lg_of M e1 e2 (N48_1Fin.dual_wide hK) hc (a2 i j hc)

/-- **The rays from the second label leave the closed upper disk at its opening or at its closing.** -/
theorem exitStep (I : Inp) : Every fun d => ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (d.b.arm d.j s).run t ∈ closure (onSphere (d.C.window d.z)) →
    ∃ T ∈ Ico t 1, (∀ r ∈ Icc t T, (d.b.arm d.j s).run r ∈ closure (onSphere (d.C.window d.z))) ∧
      ((d.b.arm d.j s).run T = d.inC (pt 0) ∨ (d.b.arm d.j s).run T = d.inC pole) := by
  intro K z L R hK hR
  filter_upwards [lg_ae I K z L R hK hR] with h a i j hc s t ht h1
  obtain ⟨E, E', S, δ, A, P, s₀, s₁, t₀, t₁, G⟩ := a i j hc
  exact G.exit s ht h1

end IGBlueprint.Lib.N63_5Fin

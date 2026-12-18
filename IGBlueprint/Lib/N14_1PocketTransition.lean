import IGBlueprint.Lib.N14_1PocketClosure
import IGBlueprint.Lib.N4_6FieldCompose

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- On a common conformal half-disk the genuine transition between the two
pocket charts is continuous and injective on the closed launch cap and
holomorphic on its interior. It restores the original chart exactly. -/
theorem pocket_transition_of_cap {c d : Curve} {p q : Pocket}
    (hp : p.ofChord c) (hq : q.ofChord d) {ρ : ℝ} (hρ : 0 < ρ)
    (hcap : localCoord p.chart '' halfDisk ρ ⊆ points q.dom)
    (hentry : p.entry = q.entry) (hexit : p.exit = q.exit) :
    let K := closure (pt '' halfDisk ρ)
    let F := InverseOn q.chart (closure half) ∘ p.chart
    ContinuousOn F K ∧ InjOn F K ∧ MapsTo F K (closure half) ∧
      MapsTo F (pt '' halfDisk ρ) half ∧ F (pt 0) = pt 0 ∧
      pole ∉ F '' K ∧ DifferentiableOn ℂ (localCoord F) (halfDisk ρ) ∧
      EqOn (q.chart ∘ F) p.chart K := by
  intro K F
  let S := pt '' halfDisk ρ
  have hS : S ⊆ half := image_mono fun z hz => (N26_2.mem_halfDisk.1 hz).1
  have hK : K ⊆ closure half := closure_mono hS
  have hpc := hp.2.2.2.2.1
  have hqc := hq.2.2.2.2.1
  have hmap : MapsTo p.chart S (onSphere q.dom) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨u,hu,he⟩ := hpc.1.1.1.2.2.1.mapsTo (hS ⟨z,hz,rfl⟩)
    have hloc : localCoord p.chart z = u := by change value (p.chart (pt z)) = u; rw [← he]; rfl
    exact ⟨u,hloc ▸ hcap ⟨z,hz,rfl⟩,he⟩
  have hmapcl : MapsTo p.chart K (q.chart '' closure half) := by
    rw [pocket_chart_image_closure hq]
    exact hmap.closure_of_continuousOn (hpc.1.1.2.mono hK)
  have hF (z : Sph) (hz : z ∈ K) : F z ∈ closure half ∧ q.chart (F z) = p.chart z :=
    inverseOn_spec (hmapcl hz)
  have hFcont : ContinuousOn F K :=
    (continuousOn_inverseOn isClosed_closure.isCompact hqc.1.1.2 hqc.2).comp
      (hpc.1.1.2.mono hK) hmapcl
  have hFinj : InjOn F K := by
    intro z hz y hy he
    apply hpc.2 (hK hz) (hK hy)
    rw [← (hF z hz).2,← (hF y hy).2,he]
  have hFS : MapsTo F S half := by
    intro z hz
    obtain ⟨y,hy,he⟩ := hqc.1.1.1.2.2.1.surjOn (hmap hz)
    have he' : F z = y := hqc.2 (hF z (subset_closure hz)).1 (subset_closure hy)
      ((hF z (subset_closure hz)).2.trans he.symm)
    rw [he']; exact hy
  have h0K : pt 0 ∈ K := by
    change pt 0 ∈ closure (pt '' halfDisk ρ)
    rw [N6_3Nest.closure_semi hρ]
    exact ⟨0,by simp [N6_3Nest.cdisk,hρ.le],rfl⟩
  have hF0 : F (pt 0) = pt 0 := hqc.2 (hF _ h0K).1 N17_2Chart.pt_zero_mem
    ((hF _ h0K).2.trans hentry)
  have hFpole : pole ∉ F '' K := by
    rintro ⟨z,hz,he⟩
    have hzpole : z = pole := hpc.2 (hK hz) N17_2Chart.pole_mem
      (by rw [← (hF z hz).2,he]; exact hexit.symm)
    have hz' : z ∈ closure (pt '' halfDisk ρ) := hz
    rw [N6_3Nest.closure_semi hρ] at hz'
    obtain ⟨u,hu,hu'⟩ := hz'
    exact OnePoint.coe_ne_infty _ (hu'.trans hzpole)
  have hDH : halfDisk ρ ⊆ H := fun z hz => (N26_2.mem_halfDisk.1 hz).1
  obtain ⟨hpd,hpm,hpi,hpim,hpa⟩ := N4_5J.pocket_facts hp
  obtain ⟨hqd,hqm,hqi,hqim,hqa⟩ := N4_5J.pocket_facts hq
  let G := Function.invFunOn (localCoord q.chart) H
  have hGinv : LeftInvOn G (localCoord q.chart) H := fun z hz => hqi.leftInvOn_invFunOn hz
  have hGd : DifferentiableOn ℂ G (points q.dom) := by
    intro z hz
    have hz' : z ∈ localCoord q.chart '' H := hqim.symm ▸ hz
    exact (SmallGammaGeodesics.CC.hasDerivAt_leftInv QuantumZipper.isOpen_H hqd hqi hGinv hz').differentiableAt.differentiableWithinAt
  have hlocal : EqOn (localCoord F) (G ∘ localCoord p.chart) (halfDisk ρ) := by
    intro z hz
    have hFz : F (pt z) ∈ half := hFS ⟨z,hz,rfl⟩
    obtain ⟨u,hu,he⟩ := hFz
    have hloc : localCoord F z = u := by change value (F (pt z)) = u; rw [← he]; rfl
    have heq : localCoord q.chart u = localCoord p.chart z := by
      change value (q.chart (pt u)) = value (p.chart (pt z))
      rw [he,(hF _ (subset_closure (show pt z ∈ S from ⟨z,hz,rfl⟩))).2]
    rw [hloc,Function.comp_apply,← heq,hGinv hu]
  have hdiff := (hGd.comp (hpd.mono hDH) (fun z hz => hcap ⟨z,hz,rfl⟩)).congr hlocal
  exact ⟨hFcont,hFinj,fun z hz => (hF z hz).1,hFS,hF0,hFpole,hdiff,fun z hz => (hF z hz).2⟩

end IGBlueprint.Lib.N14_1

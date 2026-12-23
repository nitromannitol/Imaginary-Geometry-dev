import IGBlueprint.Lib.N50_2FinSnd
import IGBlueprint.Lib.N50_2FinOcp

/-!
# Node 50.2: `BandStep`

`bnd_of`: the two bands of a host give the banks of the lifted path, with the terminal cells behind the common disk. `bandForm`: these banks exist
for each clean host, in the explicit form of `N50_2FinLdf`; `bandStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (Is lift_ok lift_unique liftC trace_eq fmem)
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N36_2Fin (Fit)

/-- **The two bands are the banks of the lifted path.** -/
theorem bnd_of {d : Host} {F : SphereMap} {C : Chamber} {Z : BankPair} (hF : Fra d F C) (Rr : Rgd d.q (RT d.K d.q d.g)) (B : Bnp d F C Z) :
    Bnd d C Z := by
  obtain ⟨⟨Z₁, Z₂, G₁, G₂, X₁, X₂, τ₁, τ₂, σ, J, O, h2, hc, hl2, hin, hdp, -⟩, hat, r0, r1⟩ := B
  have hdis : Z.disks = G₁ ∪ G₂ := disks_eq J.pre
  have ep : pth d = liftC (RT d.K d.q d.g) := trace_eq Rr.whole Rr.gen _ Rr.start
  obtain ⟨k1, k2, k3, _k4, _k5⟩ := lift_ok Rr.whole Rr.gen d.q Rr.start
  rw [← ep] at k1 k2 k3
  have is : Is Z (pth d) := is_of J.pre (by rw [J.closed]; exact union_subset (O.sub.trans (closure_mono hF.sub)) h2) (by
    rintro T (hT | hT)
    · exact (O.ins T hT).trans hF.sub
    · exact (hc T hT).1)
  have h0 : pt 0 ∉ Z₁.closed := fun h => by
    have h3 : pt 0 ∈ X₂.trace := by
      rw [J.two.path.rest.trace]; exact ⟨1, ⟨J.cut.1.2.le, le_rfl⟩, r1⟩
    have h4 := J.only h (N47_2Fin.trace_closed J.two.pre h3)
    have h5 : C.last (pth d) ∈ (pth d).times (pt 0) := ⟨⟨J.cut.1.1.le, J.cut.1.2.le⟩, h4.symm⟩
    rw [k3] at h5
    exact J.cut.1.2.ne h5
  have hdeep : Deep Z.closed := fun N => by
    obtain ⟨V, hV, hV0, h⟩ := hdp N
    refine ⟨V ∩ Z₁.closedᶜ, hV.inter (N57_2Fin.band_closed Z₁).isOpen_compl, ⟨hV0, h0⟩, fun x hx hxV hx0 => ?_⟩
    rw [J.closed] at hx
    exact h x (hx.resolve_left hxV.2) hxV.1 hx0
  have hinj : InjOn (coverDisk d.q) Z.occupied := fun x hx y hy e => by
    unfold BankPair.occupied at hx hy
    rw [hdis] at hx hy
    exact hin hx hy (congrArg (fun p => d.inC (diskToHalf d.q p)) e)
  have hlv : ∀ T ∈ Z.disks, T.leave ≠ pt 0 := fun T hT e => by
    rw [hdis] at hT
    rcases hT with hT | hT
    · have h3 := (J.one.last hT).2.2
      have h4 : T.leave ∈ (pth d).trace := (J.pre.tiled.1 T (.inl hT)).2.2.1
      have h5 : T.last (pth d) ∈ (pth d).times (pt 0) := ⟨fmem _ _, (first_run h4).trans e⟩
      rw [k3] at h5
      have h6 : T.last (pth d) = 1 := h5
      linarith [J.cut.1.2]
    · exact hl2 T hT e
  refine ⟨⟨k1, k2, k3, fun Y hY => ?_, occ_band is k2 hinj hdeep hlv⟩, ?_, fun T hT => ?_⟩
  · show pth d = Y
    rw [ep]; exact (lift_unique Rr.whole Rr.gen d.q Rr.start hY).symm
  · rw [← hat]; exact J.one.csub J.con1
  · rw [hdis] at hT
    rcases hT with hT | hT
    · exact .inl ⟨O.ins T hT, (J.one.last hT).2.2⟩
    · exact .inr ⟨(hc T hT).2.1, (J.two.first hT).2.1, (hc T hT).2.2⟩

/-- **The explicit form.** -/
theorem eq_of {d : Host} {F : SphereMap} {C : Chamber} {Z : BankPair} (hF : Fra d F C) (Rr : Rgd d.q (RT d.K d.q d.g)) (B : Bnp d F C Z) :
    BandEq d F C Z := by
  have hB := bnd_of hF Rr B
  obtain ⟨⟨Z₁, Z₂, G₁, G₂, X₁, X₂, τ₁, τ₂, σ, J, O, h2, hc, -, -, -, Φ, hΦ, ht⟩, -, -, -⟩ := B
  refine ⟨hB, fun T hT hTC => ?_, Φ, hΦ, fun s => ?_⟩
  · have hd := N57_2Fin.disk_conn hT
    rw [disks_eq J.pre] at hT
    rcases hT with hT | hT
    · exact O.gap T hT
    · obtain ⟨x, hx⟩ := hd.1
      exact absurd (hTC hx) (disjoint_left.1 (hc T hT).2.1 hx)
  · rw [← ht s]
    have e : (Z₁ s).trace = ((bnk d s).map (F ∘ exchange)).trace := by rw [O.eq]; rfl
    rw [← e]
    exact Subset.antisymm (fun w hw => J.split hw) (union_subset J.one.tsub J.two.tsub)

/-- **The banks of a clean host, explicitly.** -/
theorem bandForm : BandForm := by
  intro A K z L R hK hR
  have hF := N48_3Fin.fill_dev hK.1 A.h362
  have hv := (A.h483 K hK).1
  have h2K := N48_1Fin.dual_wide hK
  have hu : ∀ i, ∀ᵐ h ∂N28_4Fin.plaw (N28_4Fin.sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l →
      (N36_2Fin.trv (dual K) (z i) l h).times (pt 0) = {0} := fun i => by
    filter_upwards [N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i),
      N36_2Fin.ae_fit A.h343 A.h344 hK.1 (hR.two i) (N48_3Fin.bare_zero hK hF)] with h h1 h2 l hl
    rw [h1 l hl]; exact h2 l hl
  filter_upwards [mk_ae A K z L R hK hR, siteStep A K z L R hK hR, blo_ae A K z L R hK hR,
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) (rv_ae A hK),
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) (stg_ae hK.1),
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) hv, ae_all_iff.2 hu, rad_ae A K z L R hK hR, rz_ae A K z L R hK hR,
    lns_ae A K z L R hK hR, one_ae A K z L R hK hR]
    with h hM hS hB hV hG hf h0 hr hz hL hO i j hc F C hFra Kc
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨Q₀, θ₀, B⟩ := hB i j hc
  have Rr := hr i j hc
  obtain ⟨R₀, T₀, W⟩ := res_det hK M hc S B (hG j _ S.walls S.scaled) (hV j _ S.walls S.scaled) (hf j _ S.walls S.scaled).2.2.2 h2K
    (h0 i _ ⟨hc.2.1, hc.2.2.1⟩)
  obtain ⟨s₁, Cg⟩ := cfg_of M hc S B
  obtain ⟨ι, x, Rz'⟩ := hz i j hc
  obtain ⟨T, θ, Q, Ln, eθ, eQ⟩ := hL i j hc Q₀ θ₀ B
  obtain ⟨Z₁, G₁, O⟩ := hO i j hc F C hFra
  obtain ⟨Z, hZ⟩ := bnp_det hc S R₀ hFra Kc Rr Rz' B Cg W Ln eθ eQ O
  exact ⟨Z, eq_of hFra Rr hZ⟩

/-- **The banks of a clean host.** -/
theorem bandStep : BandStep := bandForm.band

end IGBlueprint.Lib.N50_2Fin

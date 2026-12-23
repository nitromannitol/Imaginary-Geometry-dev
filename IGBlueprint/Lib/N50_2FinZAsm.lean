import IGBlueprint.Lib.N50_2FinZHst

/-!
# Node 50.2, step `LastStep`: the assembly

`Bare K u g`: what is used of the field of the upper disk at a fixed target `u`. `bare_ae`: it holds for almost every field. `Low K g`: what is used of
the critical field. `hostStep_of`: the host at the place of the target, from `MarkStep`, `LowStep`, `BandMk`. `lastStep_of`: these give `LastStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw Fit fld trv J)
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N48_4Fin (Cho)

variable {K : ℝ} {u : ℂ}

/-- What is used of the field of the upper disk at the target `u`. -/
structure Bare (K : ℝ) (u : ℂ) (g : HField) : Prop where
  zero : (plainFill K g).times (pt 0) = {0}
  rgd : Rgd u (RT K u g)
  prj : (plainFill K g).projectsTo half (pt u) ((RT K u g).path.map (diskToHalf u))

theorem bare_ae (I : Inp) (hK : narrow K) (hu : u ∈ H) : ∀ᵐ g ∂J K, Bare K u g := by
  obtain ⟨⟨⟨-, -, -, h4, -⟩, -⟩, -⟩ := I.h362 K hK.1
  filter_upwards [N48_3Fin.bare_zero hK (N48_3Fin.fill_dev hK.1 I.h362), rset_ae I.h353 hK hu, h4 _ (subset_closure ⟨u, hu, rfl⟩)] with g h1 h2 h3
  have h5 := rgd_of h2
  rw [show N49_1Fin.RTm K (u, g) = RT K u g from N49_1Fin.RTm_eq hu g] at h5
  rw [N49_1Fin.branch_pt hu] at h3
  exact ⟨h1, h5, h3⟩

/-- What is used of the critical field. -/
structure Low (K : ℝ) (g : HField) : Prop where
  rv : ∃ A₀, N48_2Fin.Rv A₀ (pairedFill K g)
  cho : ∃ Q, Cho (pairedFill K g) (graphPath K (criticalPair K) g) Q
  stg : Stg K g
  fills : (pairedFill K g).fillsBefore half pole

theorem low_all (I : Inp) (hK : narrow K) : ∀ᵐ g ∂(criticalPair K).field K, Low K g := by
  filter_upwards [rv_ae I hK, cho_ae I hK, stg_ae hK.1, (I.h483 K hK).1] with g h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4.2.2.2⟩

/-- **The host at the place of the target**, from its marks. -/
theorem hostStep_of (hM : MarkStep) (hL : LowStep) (hB : BandMk) : HostStep := by
  intro I K hK hE u hu z L R hR
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  have h2K := N48_1Fin.dual_wide hK
  have hb : ∀ i, ∀ᵐ h ∂plaw (sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l →
      trv (dual K) (z i) l h = plainFill K (fld (dual K) (z i) (L i) l h) ∧ Bare K u (fld (dual K) (z i) (L i) l h) := fun i => by
    filter_upwards [N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i), N36_2Fin.ae_fit I.h343 I.h344 hK.1 (hR.two i) (bare_ae I hK hu)] with h h1 h2 l hl
    exact ⟨h1 l hl, h2 l hl⟩
  filter_upwards [mk_ae I K z L R hK hR, hM I K hK u hu z L R hR, hL I K hK u hu (Low K) (low_all I hK) z L R hR, hB I K hK hE u hu z L R hR,
    ae_all_iff.2 hb] with h m0 m1 m2 m3 m4 i j hc
  obtain ⟨q₀, L₀, R₀, a₀, b₀, M₀⟩ := m0 i j hc
  obtain ⟨A, B, q, L', R', a, b, M, W⟩ := m1 i j hc
  have low := m2 i j hc A B q L' R' a b M W
  have band := m3 i j hc A B q L' R' a b M W
  obtain ⟨t1, t2⟩ := m4 i _ ⟨hc.2.1, hc.2.2.1⟩
  set d := hst K z L R h i j with hd
  have hC := pnt_C (A := A) (B := B) M₀ h2K hc hu
  obtain ⟨c1, c2, c3⟩ := pnt_clean M₀ h2K hc hu M
  set e := pnt d (plc d u) A B with he
  have eF : upF e = plainFill K d.g := by
    show e.C.traversalOf d.z (d.c.side d.z .right) = _
    rw [hC]; exact t1
  have hBare : Bare K u d.g := t2
  obtain ⟨v1, v2, -⟩ := M.lower h2K c1
  obtain ⟨l1, l2⟩ := low _ v1 v2
  have l1 : Low K e.v := l1
  have S : Site e := site_det M h2K c1 l1.rv
  obtain ⟨Q, hQ⟩ := l1.cho
  obtain ⟨θ, Bl⟩ := blo_det M h2K W S l2 hQ
  obtain ⟨Rs, T₀, Sw⟩ := res_det hK M c1 S Bl l1.stg l1.rv l1.fills h2K (by
    show (upF e).times (pt 0) = {0}
    rw [eF]; exact hBare.zero)
  obtain ⟨F, C, Fr⟩ := covStep e hK c1 S Rs
  have Cd : Chd e F C := pth_det M c1 S Rs Fr Bl l1.stg (by rw [c2, c3]; exact hBare.rgd) Sw (by
    rw [eF, c2, c3]; exact hBare.prj)
  obtain ⟨Z, hZ⟩ := band c1 c2 c3 S Rs F C Fr Cd
  exact ⟨A, B, c1, c2, c3, S, Rs, F, C, Fr, Cd, Z, hZ⟩

/-- **`LastStep` from its three parts.** -/
theorem lastStep_of (hM : MarkStep) (hL : LowStep) (hB : BandMk) : LastStep := last_of (hostStep_of hM hL hB)

end IGBlueprint.Lib.N50_2Fin

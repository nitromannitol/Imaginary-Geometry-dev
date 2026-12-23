import IGBlueprint.Lib.N50_2FinZTyq
import IGBlueprint.Lib.N50_2FinZOnq
import IGBlueprint.Lib.N50_2FinZLst

/-!
# Node 50.2, step `LastStep`: the assembly from the fields of the lower disks only

`LowShf`: the fields of the lower disks at the place of the target, with one common index shift of the two rays. `hostStep_shf`: the banks of the
closing chord are those of a typical host with the same lower disk (`near_host`, `closing_dil`), so no property of the pair of the label and
the field is needed. `lastStep_shf`: `LowShf` gives `LastStep`.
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
open IGBlueprint.Lib.N63_1Fin (Arcs arcsStep)

/-- **The fields of the lower disks at the place of the target**, with one common index shift of the two rays. -/
def LowShf : Prop := Inp → ∀ K, narrow K → ∀ u ∈ H, ∀ Ψ : HField → Prop, (∀ᵐ g ∂(criticalPair K).field K, Ψ g) →
  ∀ z L R, Rays K z L R → Cln K z L R fun d => ∀ A B q L' R' a b, Mk (pnt d (plc d u) A B) q L' R' a b → Wo (dual K) (wls A B) →
    ∃ m : ℤ, let e := pnt d (plc d u) (A.addIndex m) (B.addIndex m)
      ∀ l : Lens, l.atWalls e.k (e.b.walls e.j) .left → l.scaled →
        Ψ (l.lowerField e.k e.u (e.b.actual e.k e.j)) ∧ l.lowerBlock e.u e.c = pairedFill e.K (l.lowerField e.k e.u (e.b.actual e.k e.j))

/-- The clean hosts of a list have all that is used. -/
theorem rdy_ae (I : Inp) : Every LastZ.Rdy := by
  intro K z L R hK hR
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  have hv := (I.h483 K hK).1
  have hu : ∀ i, ∀ᵐ h ∂plaw (N28_4Fin.sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l → (trv (dual K) (z i) l h).times (pt 0) = {0} := fun i => by
    filter_upwards [N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i), N36_2Fin.ae_fit I.h343 I.h344 hK.1 (hR.two i) (N48_3Fin.bare_zero hK hF)] with h h1 h2 l hl
    rw [h1 l hl]; exact h2 l hl
  filter_upwards [mk_ae I K z L R hK hR, siteStep I K z L R hK hR, blo_ae I K z L R hK hR,
    ae_all_iff.2 fun j => low_ae I hK (hR.two j) (rv_ae I hK), ae_all_iff.2 fun j => low_ae I hK (hR.two j) (stg_ae hK.1),
    ae_all_iff.2 fun j => low_ae I hK (hR.two j) hv, ae_all_iff.2 hu] with h hM hS hB hV hG hf h0 i j hc
  have S := hS i j hc
  exact ⟨hK, hc, hM i j hc, S, hB i j hc, hG j _ S.walls S.scaled, hV j _ S.walls S.scaled, (hf j _ S.walls S.scaled).2.2.2, h0 i _ ⟨hc.2.1, hc.2.2.1⟩⟩

theorem LastZ.Rdy.ends {d : Host} (R : LastZ.Rdy d) : (closing d).start = pt 0 ∧ (closing d).finish = pole ∧ (closing d).trace ⊆ closure half := by
  obtain ⟨q, L, R', a, b, M⟩ := R.mks
  obtain ⟨Q, θ, B⟩ := R.blo
  obtain ⟨-, T₀, W⟩ := res_det R.narrow M R.clean R.site B R.stg R.rv R.fills (N48_1Fin.dual_wide R.narrow) R.zero
  exact clo_ends W

/-- **The band of a host from the arcs of another host** with the same lower disk. -/
theorem onq_of {d e : Host} {F : SphereMap} {C : Chamber} (Rd : LastZ.Rdy d) (Re : LastZ.Rdy e) (hK : e.K = d.K) (hh : e.b.h = d.b.h) (hz : e.z = d.z)
    (hV : points (d.V.window d.u) = points (e.V.window e.u)) (Fr : Fra d F C) (Ae : Arcs e.K (depth e) (field e)) : ∃ Z G, LastZ.Onq d F C Z G := by
  obtain ⟨s, hs, hcl⟩ := LastZ.closing_dil Rd Re hK hh hz hV
  obtain ⟨e0, e1, e2⟩ := Re.ends
  have hst := PocketExist.stripChart_dil Fr.strip hs
  have hd := (N36_2Fin.Scl.cont_dil hs).continuousOn (s := closure half)
  obtain ⟨f1, f2, f3⟩ := band_move (Z := bnk e) hst Fr.sub Ae.band e0 e1 e2
  refine ⟨_, (fun B : Chamber => B.image (PocketExist.dilChart F s ∘ exchange)) '' N47_2Fin.gaps (bnk e), ?_, f2, by rintro _ ⟨B, hB, rfl⟩; exact f3 B hB⟩
  have hE : EqOn (PocketExist.dilChart F s) (F ∘ dilation s) (closure half) := fun x hx => PocketExist.dilChart_of hx
  rw [hcl, N17_2Chart.map_map (K := closure half) isClosed_closure.isCompact isClosed_closure.isCompact e2 hd (N8_1Fin.dilation_mem hs) Fr.strip.1.1.2,
    ← N17_2Chart.map_congr e2 hE]
  exact f1

/-- **The host at the place of the target**, from the fields of the lower disks. -/
theorem hostStep_shf (hL : LowShf) : HostStep := by
  intro I K hK hE u hu z L R hR
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  have h2K := N48_1Fin.dual_wide hK
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hzw : z i = z j
  · refine ae_of_all _ fun h hc => absurd hc.1 ?_
    show ¬ (N32_3Fin.ctr (dual K) h).through (z i) < (N32_3Fin.ctr (dual K) h).through (z j)
    rw [hzw]; exact lt_irrefl _
  obtain ⟨q, L', R', a, b, hq, hT, -, -, -, -, -, -, hpl⟩ := LastZ.place_ae I hK hu hR hzw
  have hR' : Rays K q L' R' := ⟨hq.dense.1, hT⟩
  have hb : ∀ᵐ h ∂plaw (N28_4Fin.sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l →
      trv (dual K) (z i) l h = N36_2Fin.plainFill K (fld (dual K) (z i) (L i) l h) ∧ Bare K u (fld (dual K) (z i) (L i) l h) := by
    filter_upwards [N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i), N36_2Fin.ae_fit I.h343 I.h344 hK.1 (hR.two i) (bare_ae I hK hu)] with h h1 h2 l hl
    exact ⟨h1 l hl, h2 l hl⟩
  have hΨ : ∀ᵐ g ∂(criticalPair K).field K, Low K g ∧ Gfl K g := (low_all I hK).and (gfl_ae I hK)
  filter_upwards [hpl, mk_ae I K z L R hK hR, hL I K hK u hu _ hΨ z L R hR, siteStep I K z L R hK hR, rad_ae I K z L R hK hR, rz_ae I K z L R hK hR, hb,
    rdy_ae I K q L' R' hK hR', arcsStep I K q L' R' hK hR'] with h p0 m0 m2 mS mR mZ m4 r1 r2 hc
  obtain ⟨E₁, E₂, Mq, Gq, A, B, Pq⟩ := p0 hc
  obtain ⟨q₀, L₀, R₀, a₀, b₀, M₀⟩ := m0 i j hc
  obtain ⟨q', L'', R'', a', b', M', W'⟩ := Pq.marks (d := hst K z L R h i j) Gq h2K hq.dense hq.dy Mq.z Mq.wz
  obtain ⟨m, low⟩ := m2 i j hc A B q' L'' R'' a' b' M' W'
  have Sd := mS i j hc
  have Rd := mR i j hc
  obtain ⟨ι, x, Rz'⟩ := mZ i j hc
  obtain ⟨t1, t2⟩ := m4 _ ⟨hc.2.1, hc.2.2.1⟩
  have M := M'.shift m
  obtain ⟨c1, c2, c3⟩ := pnt_clean M₀ h2K hc hu M
  obtain ⟨n, n1, n2⟩ := LastZ.near_host h2K hu hc Mq Gq Pq M c1
  set d := hst K z L R h i j with hd
  have W : Wo (dual K) (wls (A.addIndex m) (B.addIndex m)) := by rw [wls_shift]; exact W'
  have hC := pnt_C (A := A.addIndex m) (B := B.addIndex m) M₀ h2K hc hu
  refine ⟨A.addIndex m, B.addIndex m, c1, c2, c3, ?_⟩
  set e := pnt d (plc d u) (A.addIndex m) (B.addIndex m) with he
  have eF : upF e = N36_2Fin.plainFill K d.g := by
    show e.C.traversalOf d.z (d.c.side d.z .right) = _
    rw [hC]; exact t1
  have hBare : Bare K u d.g := t2
  obtain ⟨v1, v2, -⟩ := M.lower h2K c1
  obtain ⟨⟨l1, -⟩, l2⟩ := low _ v1 v2
  have l1 : Low K e.v := l1
  have S : Site e := site_det M h2K c1 l1.rv
  obtain ⟨Q, hQ⟩ := l1.cho
  obtain ⟨θ, Bl⟩ := blo_det M h2K W S l2 hQ
  have h0 : (upF e).times (pt 0) = {0} := by rw [eF]; exact hBare.zero
  obtain ⟨Rs, T₀, Sw⟩ := res_det hK M c1 S Bl l1.stg l1.rv l1.fills h2K h0
  obtain ⟨F, C, Fr⟩ := covStep e hK c1 S Rs
  have Rr : Rgd e.q (RT e.K e.q e.g) := by rw [c2, c3]; exact hBare.rgd
  have hm : (upF e).projectsTo half (pt e.q) ((RT e.K e.q e.g).path.map (diskToHalf e.q)) := by rw [eF, c2, c3]; exact hBare.prj
  have Cd : Chd e F C := pth_det M c1 S Rs Fr Bl l1.stg Rr Sw hm
  refine ⟨S, Rs, F, C, Fr, Cd, ?_⟩
  -- the realization
  obtain ⟨E, E', D, Rl⟩ := Rz'.rlu
  have hwin : points (e.C.window e.z) = N36_2Fin.rm e.c e.u (e.c.through e.z) := by
    have h1 := N36_2Fin.window_rm M.sites M.geo (i := a') (l := e.C) (by rw [M.wz]; exact c1.2.1) (by rw [M.z]; exact phy.2 S.u_mem)
    rwa [M.z] at h1
  have hwC : d.u ∈ points (e.C.window e.z) := by rw [hC]; exact phy.2 Sd.u_mem
  have hent : pt ((x.η (ι.A (e.c.through e.z)))⁻¹ + d.u) = e.inC (pt 0) := by
    have h1 := tail_exp (n := 0) hc Sd Rz' Rd 0
    rw [Sx_exp Rl, NNReal.coe_zero, add_zero] at h1
    have h2 : e.inC = d.inC := by unfold Host.inC; rw [hC]; rfl
    rw [h2, LastZ.Mh_start hc Sd Rd, ← h1]; rfl
  obtain ⟨α, Γ, Rc⟩ := LastZ.rzc_det M h2K W c1 S hwin Rr hm hwC Rl hent
  -- the banks
  obtain ⟨s₁, Cg⟩ := cfg_of M c1 S Bl
  obtain ⟨T, θ', Q', Ln, eθ, eQ⟩ := lns_det M h2K S (fun l h1 h2 => (low l h1 h2).2) (fun l h1 h2 => (low l h1 h2).1.2) Bl
  have Re : LastZ.Rdy e := ⟨hK, c1, ⟨_, _, _, _, _, M⟩, S, ⟨_, _, Bl⟩, l1.stg, l1.rv, l1.fills, h0⟩
  obtain ⟨Z₁, G₁, O⟩ := onq_of Re (r1 a n n1) rfl rfl Mq.z n2.symm Fr (r2 a n n1)
  obtain ⟨Z, hZ⟩ := LastZ.bnq_det c1 S Rs Fr Cd Rr Rc Bl Cg Sw Ln eθ eQ O
  exact ⟨Z, LastZ.bnq_of Fr Rr hZ⟩

/-- **`LastStep` from the fields of the lower disks at the place of the target.** -/
theorem lastStep_shf (hL : LowShf) : LastStep := last_of (hostStep_shf hL)

end IGBlueprint.Lib.N50_2Fin

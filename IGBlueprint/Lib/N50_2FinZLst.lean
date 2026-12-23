import IGBlueprint.Lib.N50_2FinZRzc
import IGBlueprint.Lib.N50_2FinZBnp
import IGBlueprint.Lib.N50_2FinZLow
import IGBlueprint.Lib.N50_2FinZMks
import IGBlueprint.Lib.N50_2FinZAsm
import IGBlueprint.Lib.N50_2FinBst

/-!
# Node 50.2, step `LastStep`: the assembly from the lower fields

`hostStep_low`: the host at the place of the target, from the marks (`markStep`) and the lower fields at this place (`LowPair`). The banks are glued as
in `bandForm`, with the realization `rzc_det` in place of the inverted ray. `lastStep_low`: so `LowPair` gives `LastStep`.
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
open IGBlueprint.Lib.N57_2Fin (lc)
open IGBlueprint.Lib.N48_4Fin (Cho)
open IGBlueprint.Lib.N63_1Fin (Arcs arcsStep)

variable {K : ℝ} {u : ℂ} {d : Host} {A B : Ray}

/-- The ground pair does not see a common index shift. -/
theorem wls_shift (A B : Ray) (m : ℤ) : wls (A.addIndex m) (B.addIndex m) = wls A B := by
  have e0 : ∀ (C : Ray) (i j : ℤ), (C.addIndex i).addIndex j = C.addIndex (i + j) := fun C i j => funext fun n => PlaneTurn.addIndex_addIndex _ i j
  have e1 : (A.addIndex m).groundIndex = A.groundIndex - m := by
    have h : Ray.atClock ⊤ (A.addIndex m) 0 = (Ray.atClock ⊤ A 0).addIndex m := rfl
    unfold Ray.groundIndex
    rw [h, N26_1Fin.index_addIndex]; ring
  have e2 : m + (A.groundIndex - m) = A.groundIndex := by ring
  unfold wls Ray.ground Ray.companion
  rw [e1, e0, e0, e2]

theorem pnt_walls (d : Host) (p : ℂ) (A B : Ray) : (pnt d p A B).b.walls (pnt d p A B).j = wls A B := rfl

/-- The marks do not see a common index shift. -/
theorem Mk.shift {p : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} (M : Mk (pnt d p A B) q L R a b) (m : ℤ) :
    Mk (pnt d p (A.addIndex m) (B.addIndex m)) q L R a b :=
  ⟨M.sites, M.geo, M.z, M.u, M.wz, M.wu.trans (wls_shift A B m).symm⟩

/-- The arcs of the closing chord, as a property of the point `qV` and the lower field. -/
def ArcP (K : ℝ) (y : ℂ) (g : HField) : Prop := ∀ d : Host, d.K = K → d.qV = y → d.v = g → Arcs d.K (depth d) (field d)

theorem arcP_of (h : Arcs d.K (depth d) (field d)) : ArcP d.K d.qV d.v := fun d' h1 h2 h3 => by
  have e1 : depth d' = depth d := by
    funext s; unfold depth driver Host.τ stage cut; rw [h1, h2, h3]
  have e2 : field d' = field d := by
    unfold field driver Host.τ stage cut; rw [h1, h2, h3]
  rw [e1, e2, h1]; exact h

/-- **The host at the place of the target**, from the lower fields. -/
theorem hostStep_low (hL : LowPair) : HostStep := by
  intro I K hK hE u hu z L R hR
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  have h2K := N48_1Fin.dual_wide hK
  have hb : ∀ i, ∀ᵐ h ∂plaw (N28_4Fin.sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l →
      trv (dual K) (z i) l h = N36_2Fin.plainFill K (fld (dual K) (z i) (L i) l h) ∧ Bare K u (fld (dual K) (z i) (L i) l h) := fun i => by
    filter_upwards [N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i), N36_2Fin.ae_fit I.h343 I.h344 hK.1 (hR.two i) (bare_ae I hK hu)] with h h1 h2 l hl
    exact ⟨h1 l hl, h2 l hl⟩
  have hΨ : ∀ᵐ g ∂(criticalPair K).field K, Low K g ∧ Gfl K g := (low_all I hK).and (gfl_ae I hK)
  have hΘ : ∀ z L R, Rays K z L R → Cln K z L R fun d => ArcP K d.qV d.v := fun z L R hR => by
    filter_upwards [arcsStep I K z L R hK hR] with h h1 i j hc
    exact arcP_of (d := hst K z L R h i j) (h1 i j hc)
  filter_upwards [mk_ae I K z L R hK hR, markStep I K hK u hu z L R hR, hL I K hK u hu _ _ hΨ hΘ z L R hR, siteStep I K z L R hK hR,
    rad_ae I K z L R hK hR, rz_ae I K z L R hK hR, ae_all_iff.2 hb] with h m0 m1 m2 mS mR mZ m4 i j hc
  obtain ⟨q₀, L₀, R₀, a₀, b₀, M₀⟩ := m0 i j hc
  obtain ⟨A, B, q, L', R', a, b, M', W'⟩ := m1 i j hc
  obtain ⟨m, low, arcs⟩ := m2 i j hc A B q L' R' a b M' W'
  have Sd := mS i j hc
  have Rd := mR i j hc
  obtain ⟨ι, x, Rz'⟩ := mZ i j hc
  obtain ⟨t1, t2⟩ := m4 i _ ⟨hc.2.1, hc.2.2.1⟩
  set d := hst K z L R h i j with hd
  have M := M'.shift m
  have W : Wo (dual K) (wls (A.addIndex m) (B.addIndex m)) := by rw [wls_shift]; exact W'
  have hC := pnt_C (A := A.addIndex m) (B := B.addIndex m) M₀ h2K hc hu
  obtain ⟨c1, c2, c3⟩ := pnt_clean M₀ h2K hc hu M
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
  obtain ⟨Rs, T₀, Sw⟩ := res_det hK M c1 S Bl l1.stg l1.rv l1.fills h2K (by
    show (upF e).times (pt 0) = {0}
    rw [eF]; exact hBare.zero)
  obtain ⟨F, C, Fr⟩ := covStep e hK c1 S Rs
  have Rr : Rgd e.q (RT e.K e.q e.g) := by rw [c2, c3]; exact hBare.rgd
  have hm : (upF e).projectsTo half (pt e.q) ((RT e.K e.q e.g).path.map (diskToHalf e.q)) := by rw [eF, c2, c3]; exact hBare.prj
  have Cd : Chd e F C := pth_det M c1 S Rs Fr Bl l1.stg Rr Sw hm
  refine ⟨S, Rs, F, C, Fr, Cd, ?_⟩
  -- the realization
  obtain ⟨E, E', D, Rl⟩ := Rz'.rlu
  have hwin : points (e.C.window e.z) = N36_2Fin.rm e.c e.u (e.c.through e.z) := by
    have h1 := N36_2Fin.window_rm M.sites M.geo (i := a) (l := e.C) (by rw [M.wz]; exact c1.2.1) (by rw [M.z]; exact phy.2 S.u_mem)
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
  obtain ⟨e0, e1, e2⟩ := clo_ends Sw
  obtain ⟨f1, f2, f3⟩ := band_move (Z := bnk e) Fr.strip Fr.sub (arcs e rfl rfl rfl).band e0 e1 e2
  have O : One e F C _ _ := ⟨rfl, f1, f2, by rintro _ ⟨B, hB, rfl⟩; exact f3 B hB, by rintro _ ⟨B, hB, rfl⟩; exact ⟨B, hB, rfl⟩⟩
  obtain ⟨Z, hZ⟩ := LastZ.bnp_det' c1 S Rs Fr Cd Rr Rc Bl Cg Sw Ln eθ eQ O
  exact ⟨Z, bnd_of Fr Rr hZ⟩

/-- **`LastStep` from the lower fields at the place of the target.** -/
theorem lastStep_low (hL : LowPair) : LastStep := last_of (hostStep_low hL)

end IGBlueprint.Lib.N50_2Fin

import IGBlueprint.Lib.N50_2FinRlp
import IGBlueprint.Lib.N50_2FinBlo
import IGBlueprint.Lib.N36_2FinRad
import IGBlueprint.Lib.N34_5FinTop
import IGBlueprint.Lib.N48_4FinLaw

/-!
# Node 50.2: the inverted ray of a host

`Rz d i x`: the contour of the host `d`, seen from its label `u`, is the inverted plane ray `x` with the chain `i`; after the level of the label `z`
the chain is the radial path of the field of the upper disk (`Match`). `rz_ae`: such a ray exists almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites sheet_pos Open34_3)
open IGBlueprint.Lib.N36_2Fin (Two flw vis Chn Match Fit At RadStep Lev rm)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N48_4Fin (Blk)

/-- The step `RadStep` of node 36.2, with the properties of the plane ray. -/
theorem radStep' (h3 : Open34_3) (h4 : Open34_4) (h5 : N36_2Fin.Open34_5) (K : ℝ) (hK : 4 < K)
    (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (hq : Sites q u) (hT : ∀ i, Two (dual K) (q i) (L i) (R i)) :
    ∃ (e : PlaneField → Inward) (X : PlaneField → PlaneRay), ∀ᵐ h ∂plaw (sd (dual K)),
      Chn (dual K) u q (L · h) (R · h) (ctr (dual K) h) (e h) (X h) ∧ ((X h).generated ∧ N29_1.TipProps (X h)) ∧
      ∀ i l y, (ctr (dual K) h).through (q i) < (ctr (dual K) h).through u → Fit (dual K) (L i h) (R i h) l → At l (q i) u y →
        Match K (e h) ((e h).A ((ctr (dual K) h).through (q i))) (q i) u y l (N36_2Fin.fld (dual K) (q i) (L i) l h) := by
  have hk := flw hK
  have hP := isProb_plaw (good hk)
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  obtain ⟨L₀, R₀, B, -, -⟩ := N34_5Fin.exists_base IGBlueprint.Lib.N32_3Fin.n32_3 h3 h4 hk hF hq
  obtain ⟨e, X, hlaw, -, -, h6, h7⟩ := (h5 (dual K) (plaw (sd (dual K))) q (fun _ => u) id L₀ R₀ hk hP (fun i => (B.left i).2)
    (fun i => (B.right i).2)).2 0
  have hN : ∀ᵐ h ∂plaw (sd (dual K)), (e h).chain := h6.mono fun h h1 => h1.2.1.2.2
  refine ⟨e, X, ?_⟩
  have a1 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ j, h ∈ N34_5Fin.act (dual K) u q j →
      (e h).identifies (N34_5Fin.lev (dual K) q e j h) (q j) u (N34_5Fin.len (dual K) u q L₀ R₀ j h) := by
    refine ae_all_iff.2 fun j => ?_
    have h8 : ∀ᵐ h ∂N34_5Fin.lawAt (dual K) u q j, (e h).identifies (N34_5Fin.lev (dual K) q e j h) (q j) u (N34_5Fin.len (dual K) u q L₀ R₀ j h) :=
      (h7 j).1.mono fun h h1 => h1.2.2
    exact (N34_5Fin.ae_act B j).1 h8
  have a2 : ∀ᵐ h ∂plaw (sd (dual K)), ∀ j, h ∈ N34_5Fin.act (dual K) u q j → ∀ a, At (N34_5Fin.len (dual K) u q L₀ R₀ j h) (q j) u a →
      Match K (e h) (N34_5Fin.lev (dual K) q e j h) (q j) u a (N34_5Fin.len (dual K) u q L₀ R₀ j h)
        (-(N34_5Fin.len (dual K) u q L₀ R₀ j h).unsigned (dual K) (q j) (N34_5Fin.sec (dual K) L₀ j h)) :=
    ae_all_iff.2 fun j => (N34_5Fin.ae_act B j).1 (N36_2Fin.Rad.len_match hK B hN j (h7 j))
  filter_upwards [B.geo, ae_all_iff.2 fun i => N36_2Fin.smp_eq hk (hT i).1 (B.left i).2, ae_all_iff.2 fun i => N36_2Fin.smp_eq hk (hT i).2 (B.right i).2,
    h6, a1, a2, N48_4Fin.ray_facts hk (G := fun g => (X g, _)) hlaw] with h G eL eR h8 h9 h10 h11
  have key : ∀ i l, (ctr (dual K) h).through (q i) < (ctr (dual K) h).through u → Fit (dual K) (L i h) (R i h) l →
      u ∈ points (l.window (q i)) → Fit (dual K) (L₀ i h) (R₀ i h) l ∧ Fit (dual K) (L₀ i h) (R₀ i h) (N34_5Fin.len (dual K) u q L₀ R₀ i h) ∧
        l.window (q i) = (N34_5Fin.len (dual K) u q L₀ R₀ i h).window (q i) := fun i l hi hl hu => by
    rw [eL i, eR i] at hl
    exact ⟨hl, N36_2Fin.Fie.fit_len hq G hi, (N36_2Fin.same_window G hl hu).2⟩
  refine ⟨⟨h8.1, h8.2.1, h8.2.2.1, h8.2.2.2, fun i hi l hl hu => ?_⟩, h11, fun i l y hi hl hy => ?_⟩
  · obtain ⟨b1, b2, b3⟩ := key i l hi hl hu
    obtain ⟨-, c1, -⟩ := N36_2Fin.lens_same G b1 b2 b3
    obtain ⟨d1, T, d2, d3⟩ := h9 i hi
    exact ⟨d1, T, d2, fun x hx => (d3 hx).trans (c1 (subset_closure hx)).symm⟩
  · have hv := N36_2Fin.fit_valid hl
    obtain ⟨b1, b2, b3⟩ := key i l hi hl (N36_2Fin.Rad.at_window hv hy)
    obtain ⟨-, c1, -⟩ := N36_2Fin.lens_same G b1 b2 b3
    have hy' : At (N34_5Fin.len (dual K) u q L₀ R₀ i h) (q i) u y := ⟨hy.1, (c1 (subset_closure ⟨y, hy.1, rfl⟩)).symm.trans hy.2⟩
    have hf : N36_2Fin.fld (dual K) (q i) (L i) l h = -(N34_5Fin.len (dual K) u q L₀ R₀ i h).unsigned (dual K) (q i) (N34_5Fin.sec (dual K) L₀ i h) := by
      show -l.unsigned (dual K) (q i) (wallSection (dual K) (L i) id h) = _
      have hs : wallSection (dual K) (L i) id h = N34_5Fin.sec (dual K) L₀ i h := by
        unfold N34_5Fin.sec wallSection; rw [eL i]
      rw [hs, N36_2Fin.Rad.uns_same hk hq.dy G b1 b2 b3]
    rw [hf]
    obtain ⟨c, m1, m2⟩ := h10 i hi y hy'
    refine ⟨c, m1, fun ζ hζ => ?_⟩
    have hm : diskToHalf y (pt ζ) ∈ half := by
      rw [N36_2Fin.Rad.half_pt y hζ]
      exact ⟨_, N34_5FinDsk.im_bom hy.1 (mem_ball_zero_iff.1 hζ), rfl⟩
    rw [c1 (subset_closure hm)]; exact m2 ζ hζ

variable {d : Host}

/-- The two walls of the past of the host. -/
def wA (d : Host) : Passage := (incidentPair d.k (d.b.walls d.j) .left).1
def wP (d : Host) : Passage := (incidentPair d.k (d.b.walls d.j) .left).2

/-- **The inverted ray of a host.** -/
structure Rz (d : Host) (i : Inward) (x : PlaneRay) : Prop where
  rlu : ∃ E E' D, Rlu d.k E E' D d.c d.u (wA d) (wP d) i x
  chain : i.chain
  projects : i.projects x
  mat : Match d.K i (i.A (d.c.through d.z)) d.z d.u d.q d.C d.g

theorem trc_rm' (c : Contour) (u w : ℂ) (t : ℝ) : w ∈ rm (trc c u) 0 t ↔ w + u ∈ rm c u t := by
  have h1 := trc_rm (c := c) u (Iic t) 0
  rw [zero_add] at h1
  show w ∈ connectedComponentIn (((trc c u).η '' Iic t)ᶜ) 0 ↔ w + u ∈ connectedComponentIn (c.η '' Iic t)ᶜ u
  rw [h1]
  constructor
  · rintro ⟨v, hv, rfl⟩
    show v - u + u ∈ _
    rwa [sub_add_cancel]
  · exact fun h => ⟨_, h, add_sub_cancel_right w u⟩

theorem trc_lev {c : Contour} {u : ℂ} {i : Inward} (h : Lev c u i) : Lev (trc c u) 0 i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have eT := trc_through c u
  refine ⟨trc_area h1 u, fun t => ?_, by rwa [eT], by rwa [eT], by rwa [eT], fun t ht z => ?_, h7, h8, h9⟩
  · rw [eT, ← h2 t]; exact sub_eq_zero
  · rw [eT] at ht
    rw [trc_rm', ← h6 t ht, sub_zero, add_sub_cancel_right]

/-- **The realization from the label `u`**, for one host. -/
theorem rlu_det {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} (M : Mk d q L R a b) (h2K : 2 < d.k) (hw : Wo d.k (d.b.walls d.j)) {i : Inward} {x : PlaneRay}
    (C : Chn d.k d.u q L R d.c i x) (hx : x.generated) (ht : N29_1.TipProps x) :
    ∃ E E' D, Rlu d.k E E' D d.c d.u (wA d) (wP d) i x := by
  have DV : d.c.onDisks d.k (d.b.walls d.j) d.u .left := by
    have := M.geo.many h2K b .left
    rw [M.wu, M.u] at this; exact this
  obtain ⟨E, E', W, F, hE, hE'⟩ := M.geo.world
  have hu : d.u ∈ range q := M.u ▸ mem_range_self b
  obtain ⟨n, hn⟩ := hE b
  obtain ⟨m, hm'⟩ := hE' b
  have nE := W.nL _ hu
  have nE' := W.nR _ hu
  have hwl : d.b.walls d.j = ((E d.u).sequence, ((E' d.u).addIndex (m - n)).sequence) := by
    rw [← M.wu, hn, hm', M.u, N34_5Fin.wls_eq nE]
  have eA : (wA d).pos = line (E d.u) 0 := by
    have := sheet_pos nE (Seed.flow d.k 0 0) (π / 2) 0 0
    rw [N26_1Fin.addIndex_zero, add_zero] at this
    unfold wA; rw [hwl]; exact this
  have eP : (wP d).pos = line (E' d.u) (m - n + 1) := by unfold wP; rw [hwl]; exact sheet_pos nE' _ _ _ _
  have hl := trc_lev (N48_4Fin.lev_of M.sites M.geo C.contour)
  have hI : i.I = Iio (d.c.through d.u) := C.contour.1
  refine ⟨E, E', range q, W, N32_1Fin.dense_dy.mono M.sites.dy, F, hu, eA, ⟨_, eP⟩, hw.1, hw.2, ?_, hl, ?_, fun t ht => ?_, C.projects.2, trc_conv M.sites M.geo, hx, ht⟩
  · intro v hv w hw' e
    exact DV.1.injOn hv hw' (congrArg (· + d.u) e)
  · rw [trc_through]; exact hI
  · exact C.contour.2.1 t ht

/-- **The inverted ray of a host**, almost surely. -/
theorem rz_ae (A : Inp) : Every fun d => ∃ i x, Rz d i x := by
  intro K z L R hK hR
  have hk := flw hK.1
  have h2K := N48_1Fin.dual_wide hK
  have h5 : N36_2Fin.Open34_5 := IGBlueprint.Lib.N34_5Fin.n34_5_top A.h342 A.h343 A.h344
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hzw : z i = z j
  · refine ae_of_all _ fun h hc => absurd hc.1 ?_
    show ¬ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j)
    rw [hzw]; exact lt_irrefl _
  obtain ⟨q, L', R', a, b, hq, hT, ha, hb, e1, e2, e3, e4⟩ := exists_pair hk hzw (hR.two i) (hR.two j)
  obtain ⟨e, X, he⟩ := radStep' A.h343 A.h344 h5 K hK.1 (z j) q L' R' hq hT
  filter_upwards [N36_2Fin.geo_ae A.h343 A.h344 hk hq hT, he, siteStep A K z L R hK hR, wo_ae hk (hR.two j)] with h G ⟨C, X1, M⟩ hS hw hc
  have S := hS i j hc
  have Mm : Mk (hst K z L R h i j) q (fun i => L' i h) (fun i => R' i h) a b := by
    refine ⟨hq, G, ha, hb, ?_, ?_⟩
    · show wls (L' a h) (R' a h) = _
      rw [e1, e2]; rfl
    · show wls (L' b h) (R' b h) = _
      rw [e3, e4]; rfl
  have hl : N36_2Fin.Fit (dual K) (L' a h) (R' a h) (hst K z L R h i j).C := by
    rw [e1, e2]; exact ⟨hc.2.1, hc.2.2.1⟩
  have hy : N36_2Fin.At (hst K z L R h i j).C (q a) (z j) (hst K z L R h i j).q := ⟨S.q_mem, by rw [ha]; exact S.q_eq⟩
  have hlt : (ctr (dual K) h).through (q a) < (ctr (dual K) h).through (z j) := by rw [ha]; exact hc.1
  have h6 := M a _ _ hlt hl hy
  rw [ha, e1] at h6
  exact ⟨e h, X h, rlu_det Mm h2K hw C X1.1 X1.2, C.contour.2.2, C.projects, h6⟩

end IGBlueprint.Lib.N50_2Fin

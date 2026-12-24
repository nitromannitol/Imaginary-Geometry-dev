import IGBlueprint.Lib.N63_1FinStp
import IGBlueprint.Lib.N50_2FinRes

/-!
# Node 63.1: the charts of the two disks of a clean host

`nob_of`: the closing point of the upper disk is not in the closure of the common disk: the traversal of the upper disk is there at its end only, and
the contour visits the common disk before it is at the second label. `sitStep`: the step `SitStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Lnk fw vis Fit trv flw)
open IGBlueprint.Lib.N50_2Fin (Mk Blo Cfg Inp cfg_of mk_ae blo_ae siteStep)

local notation "I" => unitInterval

theorem nob_of {d : Host} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} {Q : ℝ → ℝ} {θ : I → ℝ} {s : I} (M : Mk d q L R a b) (hc : d.clean)
    (S : N50_2Fin.Site d) (B : Blo d Q θ) (C : Cfg d Q θ s)
    (h1 : (d.C.traversalOf d.z (d.c.side d.z .right)).times pole = {1}) : d.inC pole ∉ closure d.D := by
  obtain ⟨g, N⟩ : ∃ g, Lnk (d.C.traversalOf d.z (d.c.side d.z .right)) d.inC (fw d.c d.z) (vis d.C d.z) g := by
    have := N36_2Fin.link M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)
    rw [M.z] at this; exact this
  set A := d.C.traversalOf d.z (d.c.side d.z .right) with hA
  set t₀ := d.c.through d.z with ht₀
  have hlt : t₀ < d.c.through d.u := hc.1
  obtain ⟨_, _, _, F, _, _⟩ := M.geo.world
  have hηu : d.c.η (d.c.through d.u) = d.u := by
    have := F.thru.val _ (mem_range_self b)
    rwa [M.u] at this
  have key : ∀ t, t₀ ≤ t → pt (d.c.η t) ∈ vis d.C d.z → ∃ r : I, A.run r ∈ half ∧ d.inC (A.run r) = pt (d.c.η t) ∧ (g r : ℝ) = N36_2Fin.usr (t - t₀) := by
    intro t ht hv
    obtain ⟨hu, hu1⟩ := N36_2Fin.usr_mem (sub_nonneg.2 ht)
    have e1 : fw d.c d.z (N36_2Fin.usr (t - t₀)) = pt (d.c.η t) := by
      unfold fw
      rw [ite_eq_left hu1]
      congr 2
      have h2 : 0 < 1 + (t - t₀) := by linarith
      unfold N36_2Fin.usr
      field_simp; ring
    obtain ⟨r, hr⟩ := N.ran ⟨_, hu⟩ (by show fw d.c d.z _ ∈ _; rw [e1]; exact hv)
    have e2 : d.inC (A.run r) = pt (d.c.η t) := by rw [N.eq r, hr]; exact e1
    refine ⟨r, N.bd _ ?_ (by rw [e2]; exact hv), e2, by rw [hr]⟩
    rw [← N.trace]; exact ⟨r, r.2, rfl⟩
  obtain ⟨ru, u1, -, u3⟩ := key _ hlt.le (by rw [hηu]; refine ⟨d.u, ?_, rfl⟩; rw [N34_5FinPrj.points_window]; exact ⟨d.u - d.z, S.u_mem, sub_add_cancel _ _⟩)
  have hru : (ru : ℝ) < 1 := lt_of_le_of_ne ru.2.2 fun e => by
    rw [e] at u1
    have h2 : A.run 1 = pole := N.finish
    rw [h2] at u1
    obtain ⟨w, -, e⟩ := u1
    exact OnePoint.coe_ne_infty _ e
  have hcA : ContinuousOn (fun r : ℝ => d.inC (A.run r)) (Icc 0 ru) := N.cf.comp (N17_2Window.continuous_run A).continuousOn fun r hr => by
    rw [← N.trace]; exact ⟨r, ⟨hr.1, hr.2.trans ru.2.2⟩, rfl⟩
  have hcl : IsClosed ((fun r : ℝ => d.inC (A.run r)) '' Icc 0 ru) := (isCompact_Icc.image_of_continuousOn hcA).isClosed
  have hsub : d.D ⊆ (fun r : ℝ => d.inC (A.run r)) '' Icc 0 ru := by
    rintro x ⟨hxC, hxV⟩
    obtain ⟨p, hp, rfl⟩ := C.ext.1.2.2.1.surjOn hxV
    obtain ⟨r, hr, rfl⟩ : p ∈ (N50_2Fin.pairedFill d.K d.v).trace := by rw [B.blk.trace]; exact subset_closure hp
    have e1 := C.img ⟨r, hr⟩
    have e1' : d.inV ((N50_2Fin.pairedFill d.K d.v).run r) = pt (d.c.η (θ ⟨r, hr⟩)) := e1
    have h2 : θ ⟨r, hr⟩ < d.c.through d.u := by rw [← N50_2Fin.trc_through]; exact B.blk.lt _
    have hw : d.c.η (θ ⟨r, hr⟩) ∈ points (d.C.window d.z) := by
      obtain ⟨w, hw, e⟩ := hxC
      rw [e1'] at e
      exact OnePoint.coe_injective e ▸ hw
    have h3 : t₀ ≤ θ ⟨r, hr⟩ := by
      rw [C.win] at hw
      by_contra hn
      exact connectedComponentIn_subset _ _ hw ⟨_, (not_le.1 hn).le, rfl⟩
    obtain ⟨r', -, r2, r3⟩ := key _ h3 ⟨_, hw, rfl⟩
    refine ⟨r', ⟨r'.2.1, ?_⟩, r2.trans e1'.symm⟩
    have h4 : (g r' : ℝ) ≤ g ru := by
      rw [r3, u3]
      unfold N36_2Fin.usr
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact N.mono.le_iff_le.1 h4
  intro hb
  obtain ⟨r, hr, e⟩ := closure_minimal hsub hcl hb
  have h2 : A.run r = pole := hc.2.2.2.1 (by rw [← N.trace]; exact ⟨r, ⟨hr.1, hr.2.trans ru.2.2⟩, rfl⟩) N1_1.pole_mem_closure_half e
  have h3 : r ∈ A.times pole := ⟨⟨hr.1, hr.2.trans ru.2.2⟩, h2⟩
  rw [h1] at h3
  exact absurd (h3 : r = 1) (hr.2.trans_lt hru).ne

/-- **Step `SitStep`.** -/
theorem sitStep : SitStep := by
  intro J K z L R hK hR
  have h2K := N48_1Fin.dual_wide hK
  have hF := N48_3Fin.fill_dev hK.1 J.h362
  have hu : ∀ i, ∀ᵐ h ∂N28_4Fin.plaw (N28_4Fin.sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l →
      (trv (dual K) (z i) l h).times pole = {1} := fun i => by
    filter_upwards [N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i),
      N36_2Fin.ae_fit J.h343 J.h344 hK.1 (hR.two i) hF.shape] with h h1 h2 l hl
    rw [h1 l hl]; exact (h2 l hl).2.2.1
  filter_upwards [mk_ae J K z L R hK hR, siteStep J K z L R hK hR, blo_ae J K z L R hK hR, ae_all_iff.2 hu] with h hM hS hB h0 i j hc
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨Q, θ, B⟩ := hB i j hc
  obtain ⟨s, C⟩ := cfg_of M hc S B
  refine ⟨?_, ?_, nob_of M hc S B C (h0 i _ ⟨hc.2.1, hc.2.2.1⟩)⟩
  · have := (N36_2Fin.disk_data M.geo (i := a) (l := (N50_2Fin.hst K z L R h i j).C) (by rw [M.wz]; exact hc.2.1)).1
    rw [M.z] at this; exact this
  · have DV : (N50_2Fin.hst K z L R h i j).c.onDisks (N50_2Fin.hst K z L R h i j).k ((N50_2Fin.hst K z L R h i j).b.walls (N50_2Fin.hst K z L R h i j).j)
        (N50_2Fin.hst K z L R h i j).u .left := by
      have := M.geo.many h2K b .left
      rw [M.wu, M.u] at this; exact this
    exact (DV.2.2 _ S.walls).2.1.1

end IGBlueprint.Lib.N63_1Fin

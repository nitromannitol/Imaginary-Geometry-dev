import IGBlueprint.Lib.S2_N11_4FrCArc
import IGBlueprint.Lib.S2_N11_4FreAsm
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N78_2Trim
import IGBlueprint.Lib.N1_1Mirror

/-!
# Node 11.4: `LiftStep` and `MarkStep`

* `liftStep : LiftStep`: over the hull `S` the chart is one to one, and `S` is compact, so its inverse is continuous
  there; the lift is the image under the inverse.
* `markStep : MarkStep`: a completed front lies in `S` and in a closed part of the box which is thinner than `|im| ≤ 1`;
  the marks lie over `F (r₀, ± 5/4)`, off both.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4FrC

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre

variable {J : Junction} {r : Side → ℝ} {r₀ : ℝ} {K₁ U S : Set Sph} {a : ChordData} {b ℓ : Side → ℝ}

/-- The hull lies in the closure of the domain. -/
theorem hull_cl (D : FreeDomain J r₀ K₁ U S) : S ⊆ closure U := fun p hp => by
  by_cases h : p ∈ half
  · exact subset_closure (D.hull_in ⟨hp, h⟩)
  · exact line_clU D (D.hull_half hp) h (off_cut_win D fun k => disjoint_left.1 D.hull_off hp k)

/-- An injective continuous map of a compact set has a continuous inverse. -/
theorem inv_cont {f : SphereMap} {T : Set Sph} (hT : IsCompact T) (hf : ContinuousOn f T) (hi : InjOn f T) :
    ContinuousOn (Function.invFunOn f T) (f '' T) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨f '' (T ∩ C), ((hT.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨Function.invFunOn_mem h2, h1⟩, Function.invFunOn_eq h2⟩, h2⟩
  · rintro ⟨⟨u, ⟨h1, h2⟩, rfl⟩, h3⟩
    refine ⟨?_, h3⟩
    show Function.invFunOn f T (f u) ∈ C
    rwa [hi.leftInvOn_invFunOn h1]

/-- **A curve in the hull of the fronts is drawn in the chart.** -/
theorem liftStep : LiftStep := by
  intro J hJ r₀ K₁ U S D r a b ℓ C c hc hs hS
  set T : Set Sph := closure half ∩ a.f ⁻¹' S with hT
  have hTc : IsCompact T := hull_compact D C
  have hfT : ContinuousOn a.f T := C.good.2.1.2.mono inter_subset_left
  have hi : InjOn a.f T := fun u hu v hv e =>
    C.inj v hv.1 u hu.1 (fun k => disjoint_left.1 D.hull_off hv.2 k) e
  have hTS : a.f '' T = S := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact hu.2
    · have h1 : p ∈ closure a.region := C.region ▸ hull_cl D hp
      rw [N77_3Fin.closure_eq C.good.2.1] at h1
      obtain ⟨u, hu, rfl⟩ := h1
      exact ⟨u, ⟨hu, hp⟩, rfl⟩
  set h : SphereMap := Function.invFunOn a.f T with hh
  have hhc : ContinuousOn h S := hTS ▸ inv_cont hTc hfT hi
  have hhm : MapsTo h S T := fun p hp => Function.invFunOn_mem (hTS.symm.subset hp)
  have hhe : ∀ p ∈ S, a.f (h p) = p := fun p hp => Function.invFunOn_eq (hTS.symm.subset hp)
  have hhi : InjOn h S := fun p hp q hq e => by rw [← hhe p hp, e, hhe q hq]
  obtain ⟨h1, h2⟩ := N27_4.map_simple_trace D.hull hS hhc hhi hc
  refine ⟨c.map h, h1, ?_, ?_, ?_⟩
  · rw [N53_2Fin.start_map_on (hhc.mono hS), hs]
    have e0 : (pt 0 : Sph) = realPt 0 := by simp [realPt]
    have e1 : a.f (pt 0) = J.e.turn (pt 0) := by
      refine C.launch.trans ?_
      exact congrArg (fun e => End.turn e (pt 0)) (hJ.models.midBox J.i).side
    exact hi (hhm D.base) ⟨e0 ▸ line_cl 0, by show a.f (pt 0) ∈ S; rw [e1]; exact D.base⟩ ((hhe _ D.base).trans e1.symm)
  · rw [h2]
    rintro _ ⟨p, hp, rfl⟩
    exact (hhm (hS hp)).1
  · rw [N17_2Chart.map_map D.hull hTc hS hhc hhm hfT, N17_2Chart.map_congr (f := a.f ∘ h) (g := id) hS fun p hp => hhe p hp]
    exact N1_1.map_id c

/-- A curve lies on its part up to the first `w` and on the rest. -/
theorem trace_cut {E : EndBox} (hE : E.valid) (z : Curve) : z.trace ⊆ (E.toW z).trace ∪ (E.fromW z).trace := by
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hE z
  have hz := N11_3Fin.run_cont z
  rw [k.toW, k.fromW, N11_3Fin.seg_trace hz N11_3Fin.I0 k.T_mem, N11_3Fin.seg_trace hz k.T_mem N11_3Fin.I1,
    uIcc_of_le k.T_mem.1, uIcc_of_le k.T_mem.2, ← image_union, Icc_union_Icc_eq_Icc k.T_mem.1 k.T_mem.2]
  exact Subset.rfl

theorem toW_sub {E : EndBox} (hE : E.valid) (z : Curve) : (E.toW z).trace ⊆ z.trace := by
  obtain ⟨T, σ, k, -, -⟩ := N11_3Fin.exists_cut hE z
  rw [k.toW, N11_3Fin.seg_trace (N11_3Fin.run_cont z) N11_3Fin.I0 k.T_mem, uIcc_of_le k.T_mem.1]
  exact image_mono (Icc_subset_Icc le_rfl k.T_mem.2)

/-- **The marks stay away from the completed fronts.** -/
theorem markStep : MarkStep := by
  intro J hJ r₀ K₁ U S D r a b ℓ C
  have hE := box_valid hJ
  obtain ⟨η, hη, hn, hp, -⟩ := (hJ.models.midInner J.i).corridor
  set Mc : Set ℂ := {z : ℂ | z.re ∈ Icc (1 : ℝ) (9 / 2) ∧ |z.im| ≤ 1 - η} with hMc
  have hMf : Mc ⊆ EndBox.frame := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2, hη.1]⟩
  have hMk : IsCompact Mc := by
    have h1 : IsClosed Mc := (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_le (Complex.continuous_im.abs) continuous_const)
    have h2 := N11_4Cut.isCompact_frame.inter_right h1
    rwa [inter_eq_self_of_subset_right hMf] at h2
  set M : Set Sph := (J.box .free).F.box.F '' Mc with hM
  have hMcl : IsClosed M := (hMk.image_of_continuousOn (hE.1.mono hMf)).isClosed
  set A : Set Sph := closure half ∩ a.f ⁻¹' (S ∪ M) with hA
  have hAc : IsClosed A := C.good.2.1.2.preimage_isClosed_of_isClosed isClosed_closure (D.hull.isClosed.union hMcl)
  -- the marks are off this set
  have hm : ∀ s : Side, realPt (s.sign * b s) ∈ Aᶜ := by
    rintro s ⟨-, hs⟩
    obtain ⟨y, hy, e⟩ : ∃ y : ℝ, |y| = 5 / 4 ∧ a.f (realPt (s.sign * b s)) = wl J r₀ y := by
      rcases C.mark s with h | h
      · exact ⟨5 / 4, by norm_num, h⟩
      · exact ⟨-(5 / 4), by norm_num, h⟩
    have hy' : |y| < 8 / 5 := by rw [hy]; norm_num
    rw [mem_preimage, e] at hs
    rcases hs with hs | ⟨z, hz, e'⟩
    · exact disjoint_left.1 D.hull_off hs (wall_mem hJ D hy').2.1
    · have h1 : z = ⟨r₀, y⟩ := hE.2.1 (hMf hz) (wall_frame D (hy'.le.trans (by norm_num))) e'
      have h2 := hz.2
      rw [h1] at h2
      have h3 : |y| ≤ 1 - η := h2
      rw [hy] at h3
      linarith [hη.1]
  choose δ hδ hδA using fun s => N78_2Trim.sBall_sub_of_open hAc.isOpen_compl (hm s)
  refine ⟨min (δ .left) (δ .right), lt_min (hδ _) (hδ _), fun c hc _ hst hsm s => ?_⟩
  have hch : c.trace ⊆ closure half := hc.2.2
  have htr : (c.map a.f).trace = a.f '' c.trace := N53_2Fin.trace_map_on (C.good.2.1.2.mono hch)
  have hzh : (c.map a.f).trace ⊆ closure half := by
    rw [htr]
    rintro _ ⟨u, hu, rfl⟩
    refine U_cl D ?_
    rw [← C.region, N77_3Fin.closure_eq C.good.2.1]
    exact mem_image_of_mem _ (hch hu)
  have hzS : (c.map a.f).trace ⊆ S ∪ M := by
    refine (trace_cut hE _).trans (union_subset_union ?_ ?_)
    · refine front_hull hJ D hst (Subset.trans ?_ hzh)
      exact toW_sub hE _
    · obtain ⟨t, ⟨ht0, ht1, -⟩, h⟩ := hsm
      change (J.mid J.i).small.n = 1 at hn
      have h0 := h 0 (by show 0 < (J.mid J.i).small.n; rw [hn]; exact Nat.one_pos)
      have ht1' : t 1 = 1 := by
        have : t (J.mid J.i).small.n = 1 := ht1
        rwa [hn] at this
      rw [zero_add, ht0, ht1', StrongMarkov.part_zero_one'] at h0
      refine h0.trans ?_
      show (J.mid J.i).small.patch 0 ⊆ M
      rw [hp]
      exact image_mono fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.le⟩
  refine disjoint_left.2 fun u hu hub => ?_
  have h1 : u ∈ A := ⟨hch hu, hzS (htr ▸ mem_image_of_mem _ hu)⟩
  have h2 : sBall (realPt (s.sign * b s)) (min (δ .left) (δ .right)) ⊆ sBall (realPt (s.sign * b s)) (δ s) := by
    have h3 : min (δ .left) (δ .right) ≤ δ s := by
      cases s
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact fun v hv => lt_of_lt_of_le hv h3
  exact hδA s (h2 hub) h1

end Lib.N11_4FrC
end IGBlueprint

import IGBlueprint.Lib.N30_1ArcSphereChart
import IGBlueprint.Lib.N11_4ArcRecord
import IGBlueprint.Lib.N11_4FitChart
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# Node 11.4: the region at the end of an arc

Near the end of an arc the points off the arc are joined off the arc inside a small disc.  So a set
off the arc and off a closed set which misses the end, and which accumulates at the end, meets every
component of the complement which accumulates there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4

theorem joined_near_end {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ a ∈ ball (γ 1) δ, ∀ b ∈ ball (γ 1) δ, a ∉ γ '' Icc 0 1 → b ∉ γ '' Icc 0 1 →
      b ∈ connectedComponentIn (ball (γ 1) r \ γ '' Icc 0 1) a := by
  set τ := γ 1 with hτ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hd : 0 < dist (γ 0) τ := dist_pos.2 fun h => zero_ne_one (hi h0 h1 h)
  set s := min r (dist (γ 0) τ) with hs
  have hs0 : 0 < s := lt_min hr hd
  set S := Icc (0 : ℝ) 1 ∩ (fun t => dist (γ t) τ) ⁻¹' Ici s with hS
  have hScl : IsClosed S :=
    ((continuous_id.dist continuous_const).comp_continuousOn hγ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hScp : IsCompact S := isCompact_Icc.of_isClosed_subset hScl inter_subset_left
  have hSne : S.Nonempty := ⟨0, h0, show s ≤ dist (γ 0) τ from min_le_right _ _⟩
  set t₀ := sSup S with ht
  have htS : t₀ ∈ S := hScp.sSup_mem hSne
  have ht1 : t₀ < 1 := by
    refine lt_of_le_of_ne htS.1.2 fun h => ?_
    have h2 : s ≤ dist (γ t₀) τ := htS.2
    rw [h, ← hτ, dist_self] at h2
    exact absurd h2 (not_le.2 hs0)
  set K := γ '' Icc 0 t₀ with hK
  have hsub : Icc (0 : ℝ) t₀ ⊆ Icc 0 1 := Icc_subset_Icc_right htS.1.2
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn (hγ.mono hsub)
  have hKne : K.Nonempty := ⟨γ 0, 0, left_mem_Icc.2 htS.1.1, rfl⟩
  have hτK : τ ∉ K := by
    rintro ⟨t, ht', e⟩
    have := hi (hsub ht') h1 e
    exact absurd (this ▸ ht'.2) (not_le.2 ht1)
  have hi0 : 0 < infDist τ K := (hKc.isClosed.notMem_iff_infDist_pos hKne).1 hτK
  refine ⟨min s (infDist τ K), lt_min hs0 hi0, fun a ha b hb haA hbA => ?_⟩
  set A := γ '' Icc 0 1 with hA
  set B := sphere τ s ∪ K with hB
  have hAc : IsCompact A := isCompact_Icc.image_of_continuousOn hγ
  have hBc : IsCompact B := (isCompact_sphere _ _).union hKc
  have hKA : K ⊆ A := image_mono hsub
  have hAB : A ∩ B = K := by
    refine Subset.antisymm ?_ fun x hx => ⟨hKA hx, Or.inr hx⟩
    rintro x ⟨⟨t, ht', rfl⟩, hx | hx⟩
    · have htm : t ∈ S := ⟨ht', (mem_sphere.1 hx).ge⟩
      exact ⟨t, ⟨ht'.1, le_csSup hScp.bddAbove htm⟩, rfl⟩
    · exact hx
  have hoff : ball τ (min s (infDist τ K)) ⊆ Bᶜ := by
    rintro x hx (h | h)
    · exact absurd (mem_sphere.1 h) (ne_of_lt ((mem_ball.1 hx).trans_le (min_le_left _ _)))
    · have h2 := infDist_le_dist_of_mem (x := τ) h
      rw [dist_comm] at h2
      exact absurd ((mem_ball.1 hx).trans_le (min_le_right _ _)) (not_lt.2 h2)
  have haAB : a ∉ A ∪ B := fun h => h.elim haA (hoff ha)
  have hbAB : b ∉ A ∪ B := fun h => h.elim hbA (hoff hb)
  have hlog := QuantumZipper.CA.Topo.hasLogOn_of_arc hγ hi
    (g := fun z => (z - a) / (z - b))
    ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      fun z hz => sub_ne_zero.2 fun h : z = b => hbA (h ▸ hz))
    (fun z hz => div_ne_zero (sub_ne_zero.2 fun h => haA (h ▸ hz))
      (sub_ne_zero.2 fun h => hbA (h ▸ hz)))
  have h₁ := QuantumZipper.CA.Topo.not_separates_of_hasLogOn hAc haA hbA hlog
  have h₂ : b ∈ connectedComponentIn Bᶜ a :=
    (convex_ball τ _).isPreconnected.subset_connectedComponentIn ha hoff hb
  have hJ := QuantumZipper.CA.Topo.janiszewski hAc hBc
    (hAB ▸ isPreconnected_Icc.image γ (hγ.mono hsub)) haAB hbAB h₁ h₂
  set C := connectedComponentIn (A ∪ B)ᶜ a with hC
  have haC : a ∈ C := mem_connectedComponentIn haAB
  have hCsub : C ⊆ (A ∪ B)ᶜ := connectedComponentIn_subset _ _
  have hCball : C ⊆ ball τ s := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
      (isClosed_closedBall (x := τ) (ε := s)).isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) (fun x hx => ?_)
      ⟨a, haC, ball_subset_ball (min_le_left _ _) ha⟩
    rcases lt_trichotomy (dist x τ) s with h | h | h
    · exact Or.inl h
    · exact absurd (Or.inr (Or.inl (mem_sphere.2 h))) (hCsub hx)
    · exact Or.inr (fun h' => not_le.2 h (mem_closedBall.1 h'))
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn haC
    (fun x hx => ?_) hJ
  exact ⟨ball_subset_ball (min_le_left _ _) (hCball hx), fun h => hCsub hx (Or.inl h)⟩

/-- A set which accumulates at the end of an arc, off the arc, meets every region off the arc which
accumulates there, when the region is a component of a set containing the complement near the end. -/
theorem meets_at_end {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    {E M A : Set Sph} (hE : IsClosed E) (hτE : pt (γ 1) ∉ E) (hτh : pt (γ 1) ∈ half) {z : Sph}
    (hA : half \ (E ∪ pt '' (γ '' Icc 0 1)) ⊆ A) (hM : Disjoint M (pt '' (γ '' Icc 0 1)))
    (hMτ : pt (γ 1) ∈ closure M)
    (hVX : Disjoint (connectedComponentIn A z) (pt '' (γ '' Icc 0 1)))
    (hVτ : pt (γ 1) ∈ closure (connectedComponentIn A z)) :
    (M ∩ connectedComponentIn A z).Nonempty := by
  have ho : IsOpen (pt ⁻¹' (half ∩ Eᶜ)) :=
    ((OnePoint.isOpenMap_coe _ (isOpen_lt continuous_const Complex.continuous_im) :
      IsOpen half).inter hE.isOpen_compl).preimage OnePoint.continuous_coe
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho (γ 1) ⟨hτh, hτE⟩
  obtain ⟨δ, hδ, hj⟩ := joined_near_end hγ hi hr
  have hnb : pt '' ball (γ 1) δ ∈ 𝓝 (pt (γ 1)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (ball_mem_nhds _ hδ)
  obtain ⟨_, ⟨a, ha, rfl⟩, haM⟩ := mem_closure_iff_nhds.1 hMτ _ hnb
  obtain ⟨_, ⟨b, hb, rfl⟩, hbV⟩ := mem_closure_iff_nhds.1 hVτ _ hnb
  have hbA : b ∉ γ '' Icc 0 1 := fun h => hVX.le_bot ⟨hbV, b, h, rfl⟩
  have haA : a ∉ γ '' Icc 0 1 := fun h => hM.le_bot ⟨haM, a, h, rfl⟩
  have h := hj b hb a ha hbA haA
  set C := connectedComponentIn (ball (γ 1) r \ γ '' Icc 0 1) b with hC
  have hbC : b ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨a, h⟩)
  have hCA : pt '' C ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := connectedComponentIn_subset _ _ hx
    refine hA ⟨(hball hx'.1).1, ?_⟩
    rintro (h' | ⟨y, hy, e⟩)
    · exact (hball hx'.1).2 h'
    · exact hx'.2 (OnePoint.coe_injective e ▸ hy)
  have hsub := (isPreconnected_connectedComponentIn.image pt
    OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn (mem_image_of_mem pt hbC) hCA
  refine ⟨pt a, haM, ?_⟩
  rw [connectedComponentIn_eq hbV]
  exact hsub (mem_image_of_mem pt h)

variable {J₀ J₁ : Junction} {κ : Shape} {x y : MidChord}
  {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}

/-- **The arc of one chord meets the region of the other.**  `γ` is the common last piece of the two
paths, a simple arc up to the tip, and the tip is off the flanks and the rest of both paths. -/
theorem meets_other (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hy : y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (h : x.record J₀ κ = y.record J₀ κ) {m : Curve} (hm : x.Arc J₀ J₁ κ m)
    {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    {Tx Ty : Set Sph} (hTx : IsClosed Tx) (hTy : IsClosed Ty)
    (hPx : x.P.trace = Tx ∪ pt '' (γ '' Icc 0 1)) (hPy : y.P.trace = Ty ∪ pt '' (γ '' Icc 0 1))
    (htip : x.P.finish = pt (γ 1)) (hfl : x.P.finish ∉ ⋃ t, (x.c t).trace)
    (hox : x.P.finish ∉ Tx) (hoy : x.P.finish ∉ Ty) (hh : x.P.finish ∈ half) :
    (m.openTrace ∩ y.d.region).Nonempty := by
  have : Finite Side :=
    Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  obtain ⟨-, -, hc, -⟩ := heights_of_record (J₁ := J₁) h
  obtain ⟨zx, -, ex⟩ := hx.region
  obtain ⟨zy, -, ey⟩ := hy.region
  have hF : IsClosed (⋃ t, (x.c t).trace) := isClosed_iUnion_of_finite fun t =>
    (isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)).isClosed
  have hstart : x.d.launch = pt (γ 1) := hx.tip.trans htip
  have hMτ : pt (γ 1) ∈ closure m.openTrace := by
    have e : m.run 0 = pt (γ 1) := hm.start.trans hstart
    have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact left_mem_Icc.2 zero_le_one
    have hcont : ContinuousWithinAt m.run (Ioo 0 1) 0 :=
      ((N1_2.continuousOn_run m) 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self
    exact e ▸ hcont.mem_closure_image h0
  have hVτ : pt (γ 1) ∈ closure y.d.region := by
    have e : y.d.f (pt 0) = pt (γ 1) := (launch_of_record hx hy h).symm.trans hstart
    have hcont : ContinuousWithinAt y.d.f half (pt 0) :=
      (hy.good.2.1.2 _ Lib.N11_4.zero_mem_closure_half).mono subset_closure
    exact e ▸ hcont.mem_closure_image Lib.N11_4.zero_mem_closure_half
  have hVsub : y.d.region ⊆ half \ ((⋃ t, (x.c t).trace) ∪ y.P.trace) := by
    rw [hc]
    conv_lhs => rw [ey]
    exact connectedComponentIn_subset _ _
  have hMsub : m.openTrace ⊆ half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace) :=
    hm.inside.trans (by conv_lhs => rw [ex]
                        exact connectedComponentIn_subset _ _)
  rw [ey, ← hc]
  refine meets_at_end hγ hi (E := (⋃ t, (x.c t).trace) ∪ Tx ∪ Ty) ((hF.union hTx).union hTy)
    ?_ (htip ▸ hh) ?_ ?_ hMτ ?_ ?_
  · rw [← htip]
    rintro ((h' | h') | h')
    exacts [hfl h', hox h', hoy h']
  · rintro p ⟨hp, hn⟩
    refine ⟨hp, ?_⟩
    rintro (h' | h')
    · exact hn (Or.inl (Or.inl (Or.inl h')))
    · rw [hPy] at h'
      rcases h' with h' | h'
      · exact hn (Or.inl (Or.inr h'))
      · exact hn (Or.inr h')
  · exact Set.disjoint_left.2 fun p hp hX => (hMsub hp).2 (Or.inr (hPx ▸ Or.inr hX))
  · rw [hc, ← ey]
    exact Set.disjoint_left.2 fun p hp hX => (hVsub hp).2 (Or.inr (hPy ▸ Or.inr hX))
  · rw [hc, ← ey]
    exact hVτ

end Lib.N11_4F
end IGBlueprint

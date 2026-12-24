import IGBlueprint.Lib.N11_4TrimRegionHull
import IGBlueprint.Lib.N11_4TrimCommon
import IGBlueprint.Lib.N11_4LabelRoom
import IGBlueprint.Lib.N11_4FitChart
import IGBlueprint.Lib.N11_4MiddleGood
import IGBlueprint.Lib.N46_1LoopZero

/-! # Node 11.4: the region of the trimmed alternative chord and the gates, without the marks

The parts of `TrimAltRegionStep` which need only `TrimAltSetup` (and `J₀.LabelRoom κ`, which keeps
the tip off the flanks): the alternative region is a component of the complement of an explicit set
(`trimRegion_base`), its base point is the one of the gates, off the first cut it shows the same
first part (`same`), the launch point is seen through the first part (`near₁`), the points behind the
gates are on the side `re < 0`, and the gates are admissible for the alternative chord except for its
marks. -/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-! ### A simple curve does not cut a disc round its finish -/

/-- Near the finish of a simple curve, two points off the curve are joined off the curve without
going far. -/
theorem tip_joined {c : Curve} (hs : c.Simple) {v : ℂ} (hv : c.finish = pt v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∀ a ∈ ball v δ, ∀ b ∈ ball v δ, pt a ∉ c.trace → pt b ∉ c.trace →
      b ∈ connectedComponentIn (ball v ε ∩ {z | pt z ∉ c.trace}) a := by
  have hrc : ContinuousOn c.run unitInterval := N11_3Fin.run_cont c
  have hrun1 : c.run 1 = pt v := hv
  have h1 : ∀ᶠ t in 𝓝[unitInterval] (1 : ℝ), c.run t ∈ pt '' ball v (ε / 4) := by
    refine (hrc 1 N11_3Fin.I1).tendsto.eventually_mem ?_
    rw [hrun1]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
      (mem_image_of_mem _ (mem_ball_self (by linarith)))
  obtain ⟨η, hη, h1⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set t1 : ℝ := max (1 - η / 2) 0 with ht1
  have t10 : 0 ≤ t1 := le_max_right _ _
  have t11 : t1 < 1 := max_lt (by linarith) one_pos
  have sub1 : Icc t1 1 ⊆ unitInterval := fun t ht => ⟨t10.trans ht.1, ht.2⟩
  have tail : ∀ t ∈ Icc t1 1, c.run t ∈ pt '' ball v (ε / 4) := by
    intro t ht
    refine h1 ⟨?_, sub1 ht⟩
    have h2 : 1 - η / 2 ≤ t := (le_max_left _ _).trans ht.1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.2]
  set γ : ℝ → ℂ := fun t => value (c.run t) with hγ
  have ptγ : ∀ t ∈ Icc t1 1, pt (γ t) = c.run t ∧ γ t ∈ ball v (ε / 4) := by
    intro t ht
    obtain ⟨z, hz, e⟩ := tail t ht
    have e' : γ t = z := by
      show value (c.run t) = z
      rw [← e]
      rfl
    rw [e']
    exact ⟨e, hz⟩
  have γc : ContinuousOn γ (Icc t1 1) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    exact (hrc.mono sub1).congr fun t ht => (ptγ t ht).1
  have γi : InjOn γ (Icc t1 1) := by
    intro a ha b hb e
    have h2 := congrArg pt e
    rw [(ptγ a ha).1, (ptγ b hb).1] at h2
    exact hs (sub1 ha) (sub1 hb) h2
  set T : Set Sph := c.run '' Icc 0 t1 with hT
  have sub0 : Icc 0 t1 ⊆ unitInterval := fun t ht => ⟨ht.1, ht.2.trans t11.le⟩
  have Tc : IsClosed T := (isCompact_Icc.image_of_continuousOn (hrc.mono sub0)).isClosed
  have vT : pt v ∉ T := by
    rintro ⟨s, hs', e⟩
    have h2 : s = 1 := hs (sub0 hs') N11_3Fin.I1 (e.trans hrun1.symm)
    linarith [hs'.2]
  have hTo : IsOpen (pt ⁻¹' Tᶜ) := Tc.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hTo v vT
  set δ := min δ₀ (ε / 4) with hδ
  have δp : 0 < δ := lt_min hδ₀ (by linarith)
  have δ4 : δ ≤ ε / 4 := min_le_right _ _
  have δT : ∀ z ∈ ball v δ, pt z ∉ T := fun z hz => hball (ball_subset_ball (min_le_left _ _) hz)
  refine ⟨δ, δp, by linarith, fun a ha b hb hac hbc => ?_⟩
  set K1 : Set ℂ := γ '' Icc t1 1 with hK1
  set K2 : Set ℂ := (closedBall v (ε / 2) ∩ pt ⁻¹' T) ∪ sphere v (ε / 2) with hK2
  have K1c : IsCompact K1 := isCompact_Icc.image_of_continuousOn γc
  have K2c : IsCompact K2 :=
    ((isCompact_closedBall _ _).inter_right (Tc.preimage OnePoint.continuous_coe)).union
      (isCompact_sphere _ _)
  have K12 : (K1 ∩ K2).Subsingleton := by
    have key : ∀ z ∈ K1 ∩ K2, z = γ t1 := by
      rintro z ⟨⟨t, ht, rfl⟩, h2 | h2⟩
      · obtain ⟨s, hs', e⟩ := h2.2
        have e2 : s = t := hs (sub0 hs') (sub1 ht) (e.trans (ptγ t ht).1)
        have : t = t1 := le_antisymm (e2 ▸ hs'.2) ht.1
        rw [this]
      · have h3 := mem_ball.1 (ptγ t ht).2
        rw [mem_sphere.1 h2] at h3
        linarith
    exact fun x hx y hy => (key x hx).trans (key y hy).symm
  have off : ∀ z ∈ ball v δ, pt z ∉ c.trace → z ∉ K1 ∪ K2 := by
    rintro z hz hzc (⟨t, ht, rfl⟩ | h2 | h2)
    · exact hzc ⟨t, sub1 ht, (ptγ t ht).1.symm⟩
    · exact δT z hz h2.2
    · have h3 := mem_ball.1 hz
      rw [mem_sphere.1 h2] at h3
      linarith
  have j1 : b ∈ connectedComponentIn K1ᶜ a := by
    have h := InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc t11 γc γi
    exact h.isPreconnected.subset_connectedComponentIn (fun h2 => off a ha hac (Or.inl h2)) subset_rfl
      (fun h2 => off b hb hbc (Or.inl h2))
  have j2 : b ∈ connectedComponentIn K2ᶜ a := by
    have sub2 : ball v δ ⊆ K2ᶜ := by
      intro z hz h2
      rcases h2 with h2 | h2
      · exact δT z hz h2.2
      · have h3 := mem_ball.1 hz
        rw [mem_sphere.1 h2] at h3
        linarith
    exact (convex_ball v δ).isPreconnected.subset_connectedComponentIn ha sub2 hb
  have j := QuantumZipper.CA.Topo.janiszewski K1c K2c K12.isPreconnected (off a ha hac)
    (off b hb hbc) j1 j2
  set Q := connectedComponentIn (K1 ∪ K2)ᶜ a with hQ
  have aQ : a ∈ Q := mem_connectedComponentIn (off a ha hac)
  have Qsub : Q ⊆ (K1 ∪ K2)ᶜ := connectedComponentIn_subset _ _
  have Qpre : IsPreconnected Q := isPreconnected_connectedComponentIn
  have Qball : Q ⊆ ball v (ε / 2) := by
    refine Qpre.subset_left_of_subset_union isOpen_ball (isClosed_closedBall.isOpen_compl)
      (disjoint_left.2 fun z hz h2 => h2 (ball_subset_closedBall hz)) (fun z hz => ?_)
      ⟨a, aQ, ball_subset_ball (by linarith) ha⟩
    rcases lt_trichotomy (dist z v) (ε / 2) with h | h | h
    · exact Or.inl h
    · exact absurd (Or.inr (Or.inr h) : z ∈ K1 ∪ K2) (Qsub hz)
    · exact Or.inr fun h2 => (mem_closedBall.1 h2).not_gt h
  have sub3 : Q ⊆ ball v ε ∩ {z | pt z ∉ c.trace} := by
    intro z hz
    refine ⟨ball_subset_ball (by linarith) (Qball hz), ?_⟩
    rintro ⟨s, hs', e⟩
    rcases le_total s t1 with h | h
    · exact Qsub hz (Or.inr (Or.inl ⟨ball_subset_closedBall (Qball hz), s, ⟨hs'.1, h⟩, e⟩))
    · refine Qsub hz (Or.inl ⟨s, ⟨h, hs'.2⟩, ?_⟩)
      show value (c.run s) = z
      rw [e]
      rfl
  exact Qpre.subset_connectedComponentIn aQ sub3 j

/-! ### The tip is off the flanks -/

theorem tip_off_flanks {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ}
    {N₀ : ℕ} {B₀ : ℝ} {x : MidChord} (hJ : J₀.OK) (hκ : J₀.allows κ)
    (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hK : ((J₀.box κ).K).Nonempty) :
    x.P.finish ∉ ⋃ t, (x.c t).trace := by
  intro hmem
  obtain ⟨t, ht⟩ := mem_iUnion.1 hmem
  obtain ⟨hz0, hAh, hback, hPh, d1, d2⟩ := tip_facts hJ hκ hx
  obtain ⟨c', hc'K⟩ := hK
  obtain ⟨-, -, hbox, -, -, -, -, -⟩ := box_facts hJ hκ
  have hL := hJ.pos
  set z0 := (x.cross J₀ κ).finish with hz0d
  have hz0h : z0 ∈ half := hAh hz0
  have hz0B : z0 ∈ (J₀.box κ).X.B.area := hbox ▸ hz0
  have hfl := hx.flanks₀ t
  cases hfk : J₀.flank κ t with
  | none =>
    rw [hfk] at hfl
    have hnear : x.P.finish ∈ J₀.e.near (x.height₀ J₀ κ - 20 * J₀.L) := by
      refine (mem_near_iff _ _ hPh).2 ?_
      have e : J₀.e.sign * level x.P.finish = J₀.e.sign * level z0 + x.height₀ J₀ κ := by
        rw [hback]
        exact depth_dil _ _ hz0h
      rw [e]
      linarith
    exact N10_9Fin.ray_not_half (hfl ⟨ht, hnear⟩) hPh
  | some P =>
    rw [hfk] at hfl
    obtain ⟨hU, hS⟩ := hfl
    set f := zoomEnd J₀.e (x.D₀ + P.off) (x.c t) with hf
    set z1 := dilation (Real.exp (-(J₀.e.sign * (x.D₀ + P.off)))) x.P.finish with hz1
    set μ : ℝ := (J₀.box κ).off - P.off with hμ
    have hz1z0 : z1 = dilation (Real.exp (J₀.e.sign * μ)) z0 := by
      rw [hz1, hback, dil_comp hz0h]
      congr 2
      rw [hμ, MidChord.height₀]
      ring
    have hz1h : z1 ∈ half := by
      rw [hz1z0]
      obtain ⟨-, -, -, -, h⟩ := dil_half_pt hz0h (J₀.e.sign * μ)
      exact h
    have hz1d : J₀.e.sign * level z1 = J₀.e.sign * level z0 + μ := by
      rw [hz1z0]
      exact depth_dil _ _ hz0h
    have ha1 : (J₀.a : ℝ) ≤ 1 := by exact_mod_cast hJ.small.1
    have hb1 : (J₀.b : ℝ) ≤ 1 := by exact_mod_cast hJ.small.2.1
    have ha0 : (0 : ℝ) ≤ J₀.a := Nat.cast_nonneg _
    have hmax : ((max J₀.a J₀.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
    have ham : (J₀.a : ℝ) ≤ ((max J₀.a J₀.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have hz1f : z1 ∈ (J₀.e.outward f).trace := by
      have h1 : z1 ∈ f.trace := by
        have e : f.trace = dilation (Real.exp (-(J₀.e.sign * (x.D₀ + P.off)))) '' (x.c t).trace :=
          N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
        rw [e]
        exact ⟨_, ht, rfl⟩
      unfold End.outward
      split
      · exact h1
      · rw [N14_1.trace_rev_eq]; exact h1
    -- the box of the flank
    have flankbox : ∀ A : ArcLabel, A.B.valid → ∀ (K : Set Curve),
        startIn K J₀.e (20 * J₀.L) (15 * J₀.L) (centralPart A J₀.e f) → A.uses J₀.e false f →
        -(3 * J₀.L / 2) ≤ J₀.e.sign * level z1 → J₀.e.sign * level z1 ≤ 3 * J₀.L / 2 →
        A.broad.valid →
        (∀ c ∈ K, z1 ∈ c.trace → False) →
          (∀ i, i < A.broad.n → z1 ∈ A.broad.patch i → False) → False := by
      intro A hAB K hSt hUs l1 l2 hbv hcen hpat
      rcases toV_fromV_cover hAB (J₀.e.outward f) hz1f with h | h
      · have hfol : A.broad.follows (A.B.toV (J₀.e.outward f)).rev := hUs.2.2
        obtain ⟨i, hi, hp⟩ := mem_patch hbv hfol (q := z1) (by rw [N14_1.trace_rev_eq]; exact h)
        exact hpat i hi hp
      · obtain ⟨c, hc, hcz⟩ := mem_start (g := A.B.fromV (J₀.e.outward f)) hSt h hz1h (by linarith)
        exact hcen c hc hcz
    cases κ with
    | free => cases hfk
    | redraw =>
      change (if J₀.e.wallValue (J₀.p.wall t) ≠ 0 then some (J₀.edgePiece t) else none) = some P at hfk
      split_ifs at hfk with hs
      obtain rfl := Option.some.inj hfk
      have eμ : μ = (J₀.a : ℝ) * J₀.L - ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L := rfl
      have μ1 : -J₀.L ≤ μ := by rw [eμ]; nlinarith
      have μ2 : μ ≤ 0 := by rw [eμ]; nlinarith
      have v := hJ.valid.2.1 J₀.h t hs
      have hS' := hS
      obtain ⟨ty, -, hy', -⟩ := hS'
      have mix := hJ.central.mixed J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits t hs c' hc'K
      have apart := (hJ.models.apart J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits t hs).1
      refine flankbox (J₀.A.edge J₀.h t) v.1 (J₀.edgeK J₀.h t) hS hU.2.2
        (by rw [hz1d]; linarith) (by rw [hz1d]; linarith) v.2.2.2.1
        (fun c hc hcz => ?_) (fun i hi hp => ?_)
      · have h := (mix c hc).2.2.2.2.2
        refine Set.disjoint_left.1 h hcz ?_
        rw [hz1z0, eμ]
        exact ⟨z0, hz0B, rfl⟩
      · refine Set.disjoint_left.1 apart.right
          (show dilation (Real.exp (J₀.e.sign * ((J₀.a : ℝ) * J₀.L))) z0 ∈ _ from ⟨z0, hz0B, rfl⟩)
          (subset_closure ?_)
        refine mem_iUnion₂.2 ⟨i, hi, z1, hp, ?_⟩
        rw [hz1z0, dil_comp hz0h]
        congr 2
        rw [eμ]
        ring
    | walk s =>
      change (if t = s then none else some J₀.midPiece) = some P at hfk
      split_ifs at hfk with hts
      obtain rfl := Option.some.inj hfk
      have hs : J₀.e.wallValue (J₀.p.wall s) ≠ 0 := hκ
      set ν : ℝ := (J₀.a : ℝ) * J₀.L - ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L with hν
      have eμ : μ = -ν := by
        show ((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L - (J₀.a : ℝ) * J₀.L = -ν
        rw [hν]; ring
      have ν1 : -J₀.L ≤ ν := by rw [hν]; nlinarith
      have ν2 : ν ≤ 0 := by rw [hν]; nlinarith
      have hz01 : dilation (Real.exp (J₀.e.sign * ν)) z1 = z0 := by
        rw [hz1z0, dil_comp hz0h, eμ, show J₀.e.sign * ν + J₀.e.sign * -ν = 0 by ring]
        exact dil_zero hz0h
      have v := hJ.valid.1 J₀.i
      have hS' := hS
      obtain ⟨tx, -, hx', -⟩ := hS'
      have mix := hJ.central.mixed J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits s hs
      have apart := (hJ.models.apart J₀.i J₀.h J₀.j J₀.a J₀.b hJ.fits s hs).1
      refine flankbox (J₀.A.mid J₀.i) v.1 (J₀.midK J₀.i) hS hU.2.2
        (by rw [hz1d]; linarith) (by rw [hz1d]; linarith) v.2.2.2.1
        (fun c hc hcz => ?_) (fun i hi hp => ?_)
      · have h := (mix c hc c' hc'K).2.2.2.2.1
        have e : (movedTo J₀.e ν c).trace = dilation (Real.exp (J₀.e.sign * ν)) '' c.trace :=
          N62_6Fin.trace_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
        refine Set.disjoint_left.1 h (?_ : z0 ∈ _) ?_
        · rw [← hν, e, ← hz01]
          exact ⟨z1, hcz, rfl⟩
        · refine ⟨z0, ?_, ?_⟩
          · exact hz0B
          · rw [mul_zero]
            exact dil_zero hz0h
      · refine Set.disjoint_left.1 apart.left
          (subset_closure (show dilation (Real.exp (J₀.e.sign * ((J₀.a : ℝ) * J₀.L))) z1 ∈ _ from
            mem_iUnion₂.2 ⟨i, hi, z1, hp, rfl⟩))
          (?_ : _ ∈ boxAt J₀.e (((max J₀.a J₀.b : ℕ) : ℝ) * J₀.L) (J₀.A.edge J₀.h s).B)
        refine ⟨z0, hz0B, ?_⟩
        rw [hz1z0, dil_comp hz0h]
        congr 2
        rw [eμ, hν]
        ring

/-! ### Depths -/

theorem notMem_closure_near (e : End) {d : ℝ} {p : Sph} (hp : p ∈ half) (h : e.sign * level p < d) :
    p ∉ closure (e.near d) := by
  intro hc
  have hU : IsOpen (pt '' {w : ℂ | 0 < w.im ∧ e.sign * Real.log ‖w‖ < d}) := by
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    have h1 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    refine ContinuousOn.isOpen_inter_preimage (f := fun w : ℂ => e.sign * Real.log ‖w‖)
      ?_ h1 isOpen_Iio
    refine continuousOn_const.mul (ContinuousOn.log continuous_norm.continuousOn fun w hw => ?_)
    refine norm_ne_zero_iff.2 fun k => ?_
    rw [k] at hw
    exact lt_irrefl (0 : ℝ) hw
  have hpU : p ∈ pt '' {w : ℂ | 0 < w.im ∧ e.sign * Real.log ‖w‖ < d} := by
    obtain ⟨w, hw, rfl⟩ := hp
    exact ⟨w, ⟨hw, h⟩, rfl⟩
  obtain ⟨q, ⟨w, hw, rfl⟩, hq⟩ := mem_closure_iff.1 hc _ hU hpU
  have hqh : pt w ∈ half := ⟨w, hw.1, rfl⟩
  have h1 := (mem_near_iff e d hqh).1 hq
  exact absurd h1 (not_lt.2 (le_of_lt hw.2))

theorem flank_facts {J : Junction} (hJ : J.OK) {κ : Shape} {t : Side} {P : Piece}
    (h : J.flank κ t = some P) :
    P.X.B.valid ∧ P.X.B.area ⊆ band 0 (J.L / 2) ∧ P.X.broad.valid ∧ (∃ n : ℝ, Through P.X.broad J.e J.L n) ∧
      0 ≤ P.off ∧ P.off ≤ J.L := by
  have hL := hJ.pos
  have ha1 : (J.a : ℝ) ≤ 1 := by exact_mod_cast hJ.small.1
  have hmax : ((max J.a J.b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast max_le hJ.small.1 hJ.small.2.1
  have of : ∀ κ' : Shape, J.allows κ' → J.box κ' = P → 0 ≤ P.off → P.off ≤ J.L →
      P.X.B.valid ∧ P.X.B.area ⊆ band 0 (J.L / 2) ∧ P.X.broad.valid ∧ (∃ n : ℝ, Through P.X.broad J.e J.L n) ∧
        0 ≤ P.off ∧ P.off ≤ J.L := by
    intro κ' hκ' e h0 h1
    obtain ⟨⟨n, -, hT⟩, -, hbox, -, hA, hv, hbv, -⟩ := box_facts hJ hκ'
    rw [e] at hT hbox hA hv hbv
    exact ⟨hbox ▸ hv.1, hA, hbv, ⟨n, hT⟩, h0, h1⟩
  cases κ with
  | free => cases h
  | redraw =>
    change (if J.e.wallValue (J.p.wall t) ≠ 0 then some (J.edgePiece t) else none) = some P at h
    split_ifs at h with hs
    obtain rfl := Option.some.inj h
    exact of (.walk t) hs rfl (mul_nonneg (Nat.cast_nonneg _) hL.le) (mul_le_of_le_one_left hL.le hmax)
  | walk s =>
    change (if t = s then none else some J.midPiece) = some P at h
    split_ifs at h with hts
    obtain rfl := Option.some.inj h
    exact of .redraw trivial rfl (mul_nonneg (Nat.cast_nonneg _) hL.le) (mul_le_of_le_one_left hL.le ha1)

/-- A point of the half plane well short of the level `D` is off the hull. -/
theorem notMem_hull {J : Junction} (hJ : J.OK) {κ : Shape} {D : ℝ} {p : Sph} (hp : p ∈ half)
    (h : J.e.sign * level p < D - 5 * J.L) : p ∉ hull J κ D := by
  have hL := hJ.pos
  rintro (hc | hb)
  · exact notMem_closure_near J.e hp (by linarith) hc
  obtain ⟨t, ht⟩ := mem_iUnion.1 hb
  unfold behind at ht
  cases hfl : J.flank κ t with
  | none =>
    rw [hfl] at ht
    have : D ≤ J.deep D := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)
    exact notMem_closure_near J.e hp (by linarith) ht.2
  | some P =>
    rw [hfl] at ht
    obtain ⟨q, hq, e⟩ := ht
    obtain ⟨hB, hA, hbv, ⟨n, hT⟩, h0, -⟩ := flank_facts hJ hfl
    have hqh : q ∈ half := (dilation_exp_mem_half _ q).1 (e ▸ hp)
    have hdq : J.e.sign * level q < -(5 * J.L) := by
      have h1 := depth_dil J.e (D + P.off) hqh
      rw [e] at h1
      linarith
    rcases hq with ⟨z, hz, ez⟩ | hq
    · have hqa : q ∈ P.X.B.area := ⟨z, hz.1, ez⟩
      have := (depth_box J.e hB hA hqa).1
      linarith
    · refine notMem_closure_near J.e hqh hdq (closure_minimal ?_ isClosed_closure hq)
      refine iUnion₂_subset fun r hr s hs => subset_closure ?_
      obtain ⟨i, hi, hsi⟩ := mem_patch hbv hr.2.2.2.1 hs
      have h4 := hT.banks i hi ⟨hsi, hr.1 hs⟩
      have h5 : low (-(-(4 * J.L))) (J.e.turn s) := h4
      show low (-(-(5 * J.L))) (J.e.turn s)
      rcases h5 with h5 | ⟨h5, h6⟩
      · exact Or.inl h5
      · exact Or.inr ⟨h5, by linarith⟩

/-! ### The region -/

/-- Two sets cut out which agree on the closure of the first part show the same first part. -/
theorem trimAlt_agree {J₀ J₁ : Junction} {κ : Shape} {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph}
    {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x : MidChord} (g : TrimGateAt J₀ J₁ κ phys W x)
    (hreg : IsComp (half \ ((⋃ t, (x.c t).trace) ∪ x.P.trace)) x.d.region)
    (late : ∀ t, ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace ⊆ hull J₁ κ x.D₁)
    (hfl : FlankBoxes J₁ κ) {G : Set Sph}
    (hflank : (⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace) ⊆ G)
    (hcross : dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace ⊆ G)
    {T : Set Sph} (hT : Disjoint (closure (firstPart J₀ J₁ κ phys x)) T)
    (hrest : G ⊆ halfᶜ ∪ (⋃ t, (x.c t).trace) ∪ x.P.trace ∪ (hull J₀ κ x.D₀ ∪ T ∪ hull J₁ κ x.D₁)) :
    connectedComponentIn ((half \ G) \ firstCut J₀ J₁ κ phys x) (basePt J₀ J₁ κ phys x) =
      firstPart J₀ J₁ κ phys x := by
  set F : Set Sph := (⋃ t, (x.c t).trace) ∪ x.P.trace with hF
  set C : Set Sph := firstCut J₀ J₁ κ phys x with hC
  set p : Sph := basePt J₀ J₁ κ phys x with hp
  have : Finite Side :=
    Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  have hFc : IsClosed F :=
    (isClosed_iUnion_of_finite fun t => (isCompact_trace _).isClosed).union
      (isCompact_trace _).isClosed
  have hne : NeBot (𝓝[half] (pt 0)) :=
    mem_closure_iff_nhdsWithin_neBot.1 (Lib.N4_5.pt_mem_closure_half (by simp))
  obtain ⟨w, hw⟩ := g.near₀.exists
  have hpreg : p ∈ x.d.region \ C := connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, x.d.region = connectedComponentIn (half \ F) b₀ := by
    obtain ⟨b₀, -, e⟩ := hreg
    exact ⟨b₀, e⟩
  have hpb : p ∈ connectedComponentIn (half \ F) b₀ \ C := hb₀ ▸ hpreg
  have eU : firstPart J₀ J₁ κ phys x = connectedComponentIn ((half \ F) \ C) p := by
    show connectedComponentIn (x.d.region \ C) p = _
    rw [hb₀]
    exact component_of_component hpb
  have hsub : firstPart J₀ J₁ κ phys x ⊆ x.d.region \ C := connectedComponentIn_subset _ _
  have hregF : x.d.region ⊆ half \ F := hb₀ ▸ connectedComponentIn_subset _ _
  have hhull : hull J₁ κ x.D₁ ⊆ C := subset_union_right
  rw [eU]
  refine component_eq_of_agree N17_2Far.isOpen_half hFc ?_ ⟨hregF hpreg.1, hpreg.2⟩ ?_ ?_
  · refine IsClosed.union (isClosed_iUnion_of_finite fun i => ?_) (isClosed_hull hfl _)
    exact (isCompact_transverse.image_of_continuousOn
      ((g.clear i).cont.mono fun z hz => hz.1)).isClosed
  · rw [← eU]
    refine disjoint_left.2 fun q hq hqG => ?_
    have hq' := hsub hq
    have hqF := hregF hq'.1
    rcases hrest hqG with ((h | h) | h) | ((h | h) | h)
    · exact h hqF.1
    · exact hqF.2 (Or.inl h)
    · exact hqF.2 (Or.inr h)
    · exact disjoint_left.1 g.behind (subset_closure hq) (Or.inl h)
    · exact disjoint_left.1 hT (subset_closure hq) h
    · exact hq'.2 (hhull h)
  · rw [← eU]
    rintro q ⟨hqc, hqF, hqG⟩
    rcases hqF with h | h
    · obtain ⟨t, ht⟩ := mem_iUnion.1 h
      have hmono : closure (firstPart J₀ J₁ κ phys x) ⊆ closure (connectedComponentIn
          (x.d.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse) (basePt J₀ J₁ κ phys x)) :=
        closure_mono (connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left))
      rcases g.short₀ t ⟨hmono hqc, ht⟩ with h1 | h1
      · exact absurd (hflank (mem_iUnion_of_mem t h1)) hqG
      · exact hhull (late t h1)
    · exact absurd (hcross (g.pathOnly ⟨hqc, h⟩)) hqG

/-- The set cut out for the alternative chord of the path `x`, in the coordinates of the path. -/
def regionCut (J₀ J₁ : Junction) (κ : Shape) (x₀ : MidChord) (R : MidRec → Curve) (x : MidChord) : Set Sph :=
  halfᶜ ∪ (⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace) ∪
    dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
      midBase (J₀.box κ).F.box (R (trim J₀ J₁ κ x)) (x.cross J₀ κ) ∪
    closings J₀ J₁ κ x₀ (trim J₀ J₁ κ x)

section
variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph}
  {x₀ : MidChord} {R : MidRec → Curve} {Φ : MidRec → SphereMap} {x : MidChord}

/-- The trimmed flanks are on the flanks. -/
theorem trim_flank_subset (t : Side) : ((trim J₀ J₁ κ x).2.1 t).trace ⊆ (x.c t).trace :=
  N46_1.part_trace_subset _ _ _

/-- The crossing of the first box is on the path. -/
theorem cross_subset_path (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) :
    x.P.trace = dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
        ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace ∪
      dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace := by
  have FD : ∀ p : Sph, dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ))
      (dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) p) = p := by
    intro p
    rw [Real.exp_neg]
    exact N5_3Fin.dil_dil (Real.exp_pos _).ne' p
  have hpast : (x.past J₀ κ).trace = dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) '' x.P.trace := by
    unfold MidChord.past
    rw [past_trace]
  rw [← image_union, ← past_split hJ hκ hx, hpast, image_image]
  simp only [FD, image_id']

/-- The tip is not on the path before the first `v`. -/
theorem tip_off_before (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) :
    x.P.finish ∉ dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
      ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace := by
  obtain ⟨-, -, hback, -, -, -⟩ := tip_facts hJ hκ hx
  obtain ⟨-, -, -, -, -, hv, -, -⟩ := box_facts hJ hκ
  have hE : (J₀.box κ).F.box.valid := hv.1
  have hc := cross_crosses hJ hκ hx
  have Finj : Function.Injective (dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ))) :=
    (Lib.N14_2.dilationHomeo (Real.exp_pos _)).injective
  set C := x.cross J₀ κ with hC
  rintro ⟨q, hq, e⟩
  have hqz : q = C.finish := Finj (e.trans hback)
  have hext := (hx.front.2.2.2.2).2
  refine Set.disjoint_left.1 hext hq ?_
  obtain ⟨z2, ⟨h2f, h2r⟩, e2⟩ := hc.2.2.1
  obtain ⟨z3, ⟨h3s, -⟩, e3⟩ := hc.2.2.2 (show C.finish ∈ C.trace from ⟨1, N11_3Fin.I1, rfl⟩)
  have e23 : z2 = z3 := hE.2.1 h2f h3s.1 (e2.trans e3.symm)
  refine ⟨z2, ⟨h2f, by rw [h2r]; norm_num, ?_⟩, e2.trans hqz.symm⟩
  rw [e23]
  exact h3s.2.le.trans (by norm_num)

/-- The tip is off the completion. -/
theorem tip_off_completion (hJ : J₀.OK) (hκ : J₀.allows κ) (hx : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hd : TrimCompleted J₀ J₁ κ phys x₀ R x) : x.P.finish ∉ completionSet J₀ J₁ κ R x := by
  obtain ⟨-, -, hback, -, -, -⟩ := tip_facts hJ hκ hx
  have hc := cross_crosses hJ hκ hx
  have Finj : Function.Injective (dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ))) :=
    (Lib.N14_2.dilationHomeo (Real.exp_pos _)).injective
  rintro ⟨q, hq, e⟩
  have hqz : q = (x.cross J₀ κ).finish := Finj (e.trans hback)
  have h1 := hd.cross ⟨hq, hqz ▸ show (x.cross J₀ κ).finish ∈ (x.cross J₀ κ).trace from
    ⟨1, N11_3Fin.I1, rfl⟩⟩
  have h2 : (x.cross J₀ κ).run 1 = (x.cross J₀ κ).run 0 := hqz.symm.trans h1
  exact one_ne_zero (hc.1 N11_3Fin.I1 N11_3Fin.I0 h2)

/-- The closings are behind the cuts. -/
theorem closings_subset_hulls (E : MidChord.Ends J₀ J₁)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) :
    closings J₀ J₁ κ x₀ (trim J₀ J₁ κ x) ⊆ hull J₀ κ x.D₀ ∪ hull J₁ κ x.D₁ := by
  have one : ∀ (J : Junction), J.OK → ∀ (t : Side) (D₀ D H H' : ℝ),
      J.flankOK (J.flank κ t) t D₀ H (x₀.c t) → J.flankOK (J.flank κ t) t D H' (x.c t) →
      cutOf J κ t D = (fun e => if e = J₀.e then cutOf J₀ κ t x.D₀ else cutOf J₁ κ t x.D₁) J.e →
      closing J κ (x₀.c t) D₀ D t ((trim J₀ J₁ κ x).2.1 t) ⊆ hull J κ D := by
    intro J hJ t D₀ D H H' f₀ f hcut
    have hB := flankBoxes hJ κ
    cases hfk : J.flank κ t with
    | none =>
      unfold closing
      rw [hfk]
      exact empty_subset _
    | some P =>
      have har : ∀ Q, J.flank κ t = some Q → Q.X.B.area ⊆ band 0 (J.L / 2) ∧ 0 ≤ Q.off := by
        intro Q hQ
        obtain ⟨-, hA, -, -, h0, -⟩ := flank_facts hJ hQ
        exact ⟨hA, h0⟩
      refine closing_hull hJ hB har (h.simple t).1 (h.simple t).2 f₀ (hs t).1 (hs t).2 f ?_
      have hf := f
      rw [hfk] at hf
      obtain ⟨hPB, -⟩ := flank_facts hJ hfk
      obtain ⟨θ, y, hθ, -, -⟩ := used_cut hPB (hs t).1 (hs t).2 hf.1
      have e : cutOf J κ t D = P.X.gate J.e (D + P.off) := by
        unfold cutOf
        rw [hfk]
      have hZ : IsClosed (cutOf J κ t D) := e ▸ isClosed_gate hPB _ _
      have hne : ((x.c t).trace ∩ cutOf J κ t D).Nonempty := by
        have htr : (J.e.outward (x.c t)).trace = (x.c t).trace := by
          unfold End.outward
          split
          · rfl
          · exact N14_1.trace_rev_eq _
        refine ⟨(J.e.outward (x.c t)).run θ, ?_, e ▸ hθ.hit⟩
        rw [← htr]
        exact ⟨θ, Ioo_subset_Icc_self hθ.mem, rfl⟩
      have h1 := finish_cutTo J.e hZ hne
      have eg := hcut
      change cutPoint J.e ((x.c t).betweenCuts fun e => if e = J₀.e then cutOf J₀ κ t x.D₀
        else cutOf J₁ κ t x.D₁) = _
      rw [eg] at h1 ⊢
      exact cutPoint_betweenCuts J.e (x.c t) _ h1.2
  refine iUnion_subset fun t => union_subset ?_ ?_
  · refine (one J₀ E.ok₀ t x₀.D₀ x.D₀ _ _ (h.base.flanks₀ t) (ok.flanks₀ t) ?_).trans subset_union_left
    simp
  · refine (one J₁ E.ok₁ t x₀.D₁ x.D₁ _ _ (h.base.flanks₁ t) (ok.flanks₁ t) ?_).trans subset_union_right
    simp [Ne.symm E.other]

/-- **The alternative region and the first part.**  The region of the alternative chord is the
component of the base point of the gates in the complement of `regionCut`; off the first cut it shows
the same first part as the chord of the path, and the launch point is seen through that part. -/
theorem trimRegion_base (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (N : ℕ) :
    let a := farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)
    a.region = connectedComponentIn (half \ regionCut J₀ J₁ κ x₀ R x) (basePt J₀ J₁ κ phys x) ∧
      basePt J₀ J₁ κ phys x ∈ a.region ∧
      connectedComponentIn (a.region \ firstCut J₀ J₁ κ phys x) (basePt J₀ J₁ κ phys x) =
        firstPart J₀ J₁ κ phys x ∧
      (∀ᶠ w in 𝓝[half] (pt 0), a.f w ∈ firstPart J₀ J₁ κ phys x) := by
  intro a
  set z := trim J₀ J₁ κ x with hz
  set G : Set Sph := regionCut J₀ J₁ κ x₀ R x with hG
  set C : Set Sph := firstCut J₀ J₁ κ phys x with hC
  set p : Sph := basePt J₀ J₁ κ phys x with hp
  have g := h.gates x ok hs
  have hd := h.done x ok hs
  have hn := h.normal x ok hs
  have hF₀ := flankBoxes E.ok₀ κ
  have hF₁ := flankBoxes E.ok₁ κ
  have : Finite Side :=
    Finite.of_injective (fun s => decide (s = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
  -- the chart of the alternative chord
  have hU := trimU_subset J₀ J₁ κ x₀ (R z) z
  have hE : Extended a.f half (dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z) :=
    extended_dilation (Real.exp_pos _) hU hn.1
      (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1)
  have haU : a.region = dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ (R z) z :=
    hE.1.2.2.1.image_eq
  obtain ⟨cut1, cut2⟩ := trimAlt_cut J₀ J₁ κ x₀ (R z) x
  have eG : dilation (Real.exp (-midS J₁ κ z)) '' trimK J₀ J₁ κ x₀ (R z) z = G := cut2
  have haG : a.region = connectedComponentIn (half \ G)
      (dilation (Real.exp (-midS J₁ κ z)) (pt (midBasePoint J₁ κ))) := by
    rw [haU, ← eG]
    exact cut1
  have hlaunch : a.f (pt 0) = x.d.launch :=
    (farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N) (Φ := Φ)
      (x₀ := x₀) (R := R z) ok hn).1
  -- what is cut out
  set D := dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) with hD
  have hflank : (⋃ t, (z.2.1 t).trace) ⊆ G :=
    fun q hq => Or.inl (Or.inl (Or.inr hq))
  have hbase : D '' midBase (J₀.box κ).F.box (R z) (x.cross J₀ κ) ⊆ G :=
    fun q hq => Or.inl (Or.inr hq)
  have hcross : D '' (x.cross J₀ κ).trace ⊆ G :=
    (image_mono (show (x.cross J₀ κ).trace ⊆ midBase (J₀.box κ).F.box (R z) (x.cross J₀ κ) from
      subset_union_right)).trans hbase
  have hcl := closings_subset_hulls E h ok hs
  have hmid : D '' midBase (J₀.box κ).F.box (R z) (x.cross J₀ κ) =
      completionSet J₀ J₁ κ R x ∪ D '' (x.cross J₀ κ).trace := image_union _ _ _
  have htr : ∀ t, (z.2.1 t).trace ⊆ (x.c t).trace := fun t => trim_flank_subset t
  have hP := cross_subset_path E.ok₀ hκ₀ ok
  have hrest : G ⊆ halfᶜ ∪ (⋃ t, (x.c t).trace) ∪ x.P.trace ∪
      (hull J₀ κ x.D₀ ∪ completionSet J₀ J₁ κ R x ∪ hull J₁ κ x.D₁) := by
    rintro q (((hq | hq) | hq) | hq)
    · exact Or.inl (Or.inl (Or.inl hq))
    · obtain ⟨t, ht⟩ := mem_iUnion.1 hq
      exact Or.inl (Or.inl (Or.inr (mem_iUnion_of_mem t (htr t ht))))
    · rw [hmid] at hq
      rcases hq with hq | hq
      · exact Or.inr (Or.inl (Or.inr hq))
      · exact Or.inl (Or.inr (hP ▸ Or.inr hq))
    · rcases hcl hq with hq | hq
      · exact Or.inr (Or.inl (Or.inl hq))
      · exact Or.inr (Or.inr hq)
  have late : ∀ t, ((x.c t).cutTo J₁.e (cutOf J₁ κ t x.D₁)).trace ⊆ hull J₁ κ x.D₁ := by
    intro t
    refine tail_hull E.ok₁ hF₁ (h := x.height₁ J₁ κ) ?_ (hs t).1 (hs t).2 (ok.flanks₁ t)
    have hmax : (J₁.box κ).off ≤ ((max J₁.a J₁.b : ℕ) : ℝ) * J₁.L := by
      have ham : (J₁.a : ℝ) ≤ ((max J₁.a J₁.b : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      cases κ with
      | walk s => exact le_rfl
      | redraw => exact mul_le_mul_of_nonneg_right ham E.ok₁.pos.le
      | free => exact mul_le_mul_of_nonneg_right ham E.ok₁.pos.le
    exact add_le_add le_rfl hmax
  have key : connectedComponentIn ((half \ G) \ C) p = firstPart J₀ J₁ κ phys x :=
    trimAlt_agree g ok.region late hF₁ hflank hcross hd.off hrest
  have hfirst : p ∈ firstPart J₀ J₁ κ phys x := g.first 0
  -- the tip
  obtain ⟨hz0, hAh, hback, hPh, d1, d2⟩ := tip_facts E.ok₀ hκ₀ ok
  obtain ⟨v, hvH, hv⟩ := hPh
  have hPh : x.P.finish ∈ half := ⟨v, hvH, hv⟩
  have hne : NeBot (𝓝[half] (pt 0)) :=
    mem_closure_iff_nhdsWithin_neBot.1 zero_mem_closure_half
  have hdf : Tendsto x.d.f (𝓝[half] (pt 0)) (𝓝 x.d.launch) :=
    (ok.good.2.1.2 (pt 0) zero_mem_closure_half).mono_left (nhdsWithin_mono _ subset_closure)
  have haf : Tendsto a.f (𝓝[half] (pt 0)) (𝓝 x.d.launch) :=
    hlaunch ▸ (hE.2 (pt 0) zero_mem_closure_half).mono_left (nhdsWithin_mono _ subset_closure)
  have htip_clos : x.P.finish ∈ closure (firstPart J₀ J₁ κ phys x) := by
    rw [← ok.tip]
    exact mem_closure_of_tendsto hdf g.near₀
  have hflanks : x.P.finish ∉ ⋃ t, (x.c t).trace := by
    refine tip_off_flanks E.ok₀ hκ₀ ok ?_
    obtain ⟨c, hc, -⟩ := hroom.1
    exact ⟨c, hc⟩
  have hhull₀ : x.P.finish ∉ hull J₀ κ x.D₀ := fun k =>
    disjoint_left.1 g.behind htip_clos (Or.inl k)
  have hhull₁ : x.P.finish ∉ hull J₁ κ x.D₁ := by
    refine notMem_hull E.ok₁ hPh ?_
    have hsign : J₁.e.sign = -J₀.e.sign := by
      have ho := E.other
      cases h0 : J₀.e <;> cases h1 : J₁.e <;> rw [h0, h1] at ho <;>
        first
          | exact absurd rfl ho
          | simp [End.sign]
    have hd0 : J₀.e.sign * level x.P.finish =
        J₀.e.sign * level (x.cross J₀ κ).finish + x.height₀ J₀ κ := by
      rw [hback]
      exact depth_dil _ _ (hAh hz0)
    have hoff : (J₁.box κ).off ≤ J₁.L := by
      have ha1 : (J₁.a : ℝ) ≤ 1 := by exact_mod_cast E.ok₁.small.1
      have hmax : ((max J₁.a J₁.b : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast max_le E.ok₁.small.1 E.ok₁.small.2.1
      cases κ with
      | walk s => exact mul_le_of_le_one_left E.ok₁.pos.le hmax
      | redraw => exact mul_le_of_le_one_left E.ok₁.pos.le ha1
      | free => exact mul_le_of_le_one_left E.ok₁.pos.le ha1
    have hapart := ok.apart
    have hh1 : x.height₁ J₁ κ = x.D₁ + (J₁.box κ).off := rfl
    rw [E.scale] at hapart d1
    rw [hsign, neg_mul, hd0]
    have := E.ok₁.pos
    linarith
  -- a disc round the tip
  set K : Set Sph := (⋃ t, (x.c t).trace) ∪ completionSet J₀ J₁ κ R x ∪
    closings J₀ J₁ κ x₀ z ∪ hull J₀ κ x.D₀ ∪ hull J₁ κ x.D₁ ∪
    D '' ((J₀.box κ).F.box.toV (x.past J₀ κ)).trace ∪
    ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse with hK
  have hbox : (J₀.box κ).F.box.valid := (box_facts E.ok₀ hκ₀).2.2.2.2.2.1.1
  have hDc : Continuous D := N17_2Rev.continuous_dilation (Real.exp_pos _)
  have Kc : IsClosed K := by
    refine IsClosed.union (IsClosed.union (IsClosed.union (IsClosed.union (IsClosed.union
      (IsClosed.union ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact isClosed_iUnion_of_finite fun t => (isCompact_trace _).isClosed
    · exact (((isCompact_trace _).union (isCompact_vSeg hbox _ _)).image hDc).isClosed
    · exact (isCompact_closings hF₀ hF₁ x₀ z).isClosed
    · exact isClosed_hull hF₀ _
    · exact isClosed_hull hF₁ _
    · exact ((isCompact_trace _).image hDc).isClosed
    · exact isClosed_iUnion_of_finite fun i => (isCompact_transverse.image_of_continuousOn
        ((g.clear i).cont.mono fun z hz => hz.1)).isClosed
  have tipK : x.P.finish ∉ K := by
    rintro ((((((k | k) | k) | k) | k) | k) | k)
    · exact hflanks k
    · exact tip_off_completion E.ok₀ hκ₀ ok hd k
    · rcases hcl k with k | k
      · exact hhull₀ k
      · exact hhull₁ k
    · exact hhull₀ k
    · exact hhull₁ k
    · exact tip_off_before E.ok₀ hκ₀ ok k
    · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 k
      have hwr : w ∈ withRails := hw.1
      by_cases hwi : w ∈ rect
      · have h1 := (g.clear i).maps hwi
        obtain ⟨b₀, -, eb⟩ := ok.region
        rw [e] at h1
        have h2 := eb ▸ h1
        exact (connectedComponentIn_subset _ _ h2).2
          (Or.inr ⟨1, N11_3Fin.I1, rfl⟩)
      · have h1 := ((g.clear i).off w ⟨hwr, hwi⟩).2.2 0 (mem_insert _ _)
        exact h1 (e.trans ok.tip.symm)
  have hO : IsOpen ({w : ℂ | 0 < w.im} ∩ pt ⁻¹' Kᶜ) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (Kc.isOpen_compl.preimage OnePoint.continuous_coe)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO v ⟨hvH, fun k => tipK (hv ▸ k)⟩
  obtain ⟨δ, hδ, hδε, join⟩ := tip_joined ok.path_simple hv.symm hε
  -- off the path the disc is in the common part, and what is in the disc and not cut is off the path
  have inO : ∀ w ∈ ball v ε, pt w ∈ half ∧ pt w ∉ K := fun w hw =>
    ⟨⟨w, (hball hw).1, rfl⟩, (hball hw).2⟩
  have PG : ∀ w ∈ ball v ε, pt w ∈ x.P.trace → pt w ∈ G := by
    intro w hw hwP
    rw [hP] at hwP
    rcases hwP with k | k
    · exact absurd (Or.inl (Or.inr k) : pt w ∈ K) (inO w hw).2
    · exact hcross k
  have sub : ball v ε ∩ {w | pt w ∉ x.P.trace} ⊆ pt ⁻¹' ((half \ G) \ C) := by
    rintro w ⟨hw, hwP⟩
    obtain ⟨h1, h2⟩ := inO w hw
    refine ⟨⟨h1, fun hwG => ?_⟩, fun hwC => h2 ?_⟩
    · rcases hrest hwG with ((k | k) | k) | ((k | k) | k)
      · exact k h1
      · exact h2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl k))))))
      · exact hwP k
      · exact h2 (Or.inl (Or.inl (Or.inl (Or.inr k))))
      · exact h2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr k))))))
      · exact h2 (Or.inl (Or.inl (Or.inr k)))
    · rcases hwC with k | k
      · exact Or.inr k
      · exact Or.inl (Or.inl (Or.inr k))
  have nb : pt '' ball v δ ∈ 𝓝 x.d.launch := by
    rw [ok.tip, ← hv]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
      (mem_image_of_mem _ (mem_ball_self hδ))
  obtain ⟨u, ⟨q₁, hq₁, eq₁⟩, hu⟩ := ((hdf.eventually_mem nb).and g.near₀).exists
  have q₁P : pt q₁ ∉ x.P.trace := by
    intro k
    rw [← eq₁] at hu
    have h1 := (connectedComponentIn_subset _ _ hu).1
    obtain ⟨b₀, -, eb⟩ := ok.region
    exact (connectedComponentIn_subset _ _ (eb ▸ h1)).2 (Or.inr k)
  -- the alternative chart near the launch point
  have near : ∀ᶠ w in 𝓝[half] (pt 0), a.f w ∈ firstPart J₀ J₁ κ phys x ∧ a.f w ∈ a.region := by
    filter_upwards [haf.eventually_mem nb, self_mem_nhdsWithin] with w hw hwh
    have har : a.f w ∈ a.region := mem_image_of_mem _ hwh
    refine ⟨?_, har⟩
    obtain ⟨q₂, hq₂, eq₂⟩ := hw
    have q₂G : pt q₂ ∉ G := by
      rw [eq₂]
      rw [haG] at har
      exact (connectedComponentIn_subset _ _ har).2
    have q₂P : pt q₂ ∉ x.P.trace := fun k => q₂G (PG q₂ (ball_subset_ball hδε hq₂) k)
    have j := join q₁ hq₁ q₂ hq₂ q₁P q₂P
    set Q := connectedComponentIn (ball v ε ∩ {w | pt w ∉ x.P.trace}) q₁ with hQ
    have q₁Q : q₁ ∈ Q := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, j⟩)
    have hQim : pt '' Q ⊆ connectedComponentIn ((half \ G) \ C) (pt q₁) := by
      refine (isPreconnected_connectedComponentIn.image _
        OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ q₁Q)
        (image_subset_iff.2 ((connectedComponentIn_subset _ _).trans sub))
    have e1 : connectedComponentIn ((half \ G) \ C) p = connectedComponentIn ((half \ G) \ C) (pt q₁) :=
      connectedComponentIn_eq (key.symm ▸ eq₁ ▸ hu)
    rw [← eq₂, ← key, e1]
    exact hQim (mem_image_of_mem _ j)
  have hpa : p ∈ a.region := by
    obtain ⟨w, hw1, hw2⟩ := near.exists
    have hsub : firstPart J₀ J₁ κ phys x ⊆ half \ G :=
      key ▸ (connectedComponentIn_subset _ _).trans sdiff_subset
    have hpre : IsPreconnected (firstPart J₀ J₁ κ phys x) := isPreconnected_connectedComponentIn
    have h1 := hpre.subset_connectedComponentIn hw1 hsub
    rw [haG] at hw2 ⊢
    rw [connectedComponentIn_eq hw2]
    exact h1 hfirst
  have hap : a.region = connectedComponentIn (half \ G) p := by
    rw [haG] at hpa ⊢
    exact connectedComponentIn_eq hpa
  refine ⟨hap, hpa, ?_, near.mono fun w hw => hw.1⟩
  have hpC : p ∉ C := by
    have h1 : p ∈ connectedComponentIn ((half \ G) \ C) p := key.symm ▸ hfirst
    exact (connectedComponentIn_subset _ _ h1).2
  rw [hap, component_of_component ⟨hap ▸ hpa, hpC⟩, key]

/-! ### The gates for the alternative chord, without its marks -/

/-- The first gates are admissible for the alternative chord, except for its marks: continuity,
injectivity, the open rectangle in the region, the rails out of it and off the goal and the launch
point; and the part of each gate behind its middle line is seen from the base point. -/
theorem trimRegion_gates (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) (N : ℕ) :
    let a := farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)
    ∀ i, ContinuousOn (phys (x.key J₀ J₁ κ) i) withRails ∧ InjOn (phys (x.key J₀ J₁ κ) i) withRails ∧
      MapsTo (phys (x.key J₀ J₁ κ) i) rect a.region ∧
      (∀ w ∈ withRails \ rect, phys (x.key J₀ J₁ κ) i w ∉ a.region ∧
        phys (x.key J₀ J₁ κ) i w ≠ a.goal ∧ phys (x.key J₀ J₁ κ) i w ≠ a.f (realPt 0)) ∧
      ∀ w ∈ rect, w.re < 0 → phys (x.key J₀ J₁ κ) i w ∈
        connectedComponentIn (a.region \ ⋃ j, phys (x.key J₀ J₁ κ) j '' transverse)
          (basePt J₀ J₁ κ phys x) := by
  intro a i
  obtain ⟨haG, hpa, same, -⟩ := trimRegion_base E hκ₀ hroom h ok hs N
  have g := h.gates x ok hs
  have hd := h.done x ok hs
  have hn := h.normal x ok hs
  have c := g.clear i
  set z := trim J₀ J₁ κ x with hz
  set φ := phys (x.key J₀ J₁ κ) i with hφ
  have hsg := farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := N)
    (Φ := Φ) (x₀ := x₀) (R := R z) ok hn
  have rectsub : rect ⊆ withRails := fun w hw => ⟨hw.1, Ioo_subset_Icc_self hw.2⟩
  have rectc : Convex ℝ rect := by
    have e : rect = {w : ℂ | -4 < w.re} ∩ {w | w.re < 4} ∩ ({w | 0 < w.im} ∩ {w | w.im < 1}) := by
      ext w
      simp only [rect, mem_ofPred_eq, mem_inter_iff, abs_lt, mem_Ioo]
    rw [e]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have baseR : (⟨-2, 1/2⟩ : ℂ) ∈ rect := by
    refine ⟨?_, ?_, ?_⟩
    · show |(-2 : ℝ)| < 4
      norm_num
    · show (0 : ℝ) < 1/2
      norm_num
    · show (1/2 : ℝ) < 1
      norm_num
  have hregF : ∀ w ∈ rect, φ w ∈ half ∧ φ w ∉ (⋃ t, (x.c t).trace) ∧ φ w ∉ x.P.trace := by
    intro w hw
    have h1 := c.maps hw
    obtain ⟨b₀, -, eb⟩ := ok.region
    have h2 := connectedComponentIn_subset _ _ (eb ▸ h1)
    exact ⟨h2.1, fun k => h2.2 (Or.inl k), fun k => h2.2 (Or.inr k)⟩
  have maps : MapsTo φ rect a.region := by
    have hG : φ '' rect ⊆ half \ regionCut J₀ J₁ κ x₀ R x := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hregF w hw
      have hoff := disjoint_left.1 (g.offHull i) (mem_image_of_mem φ (rectsub hw))
      refine ⟨h1, ?_⟩
      rintro (((k | k) | k) | k)
      · exact k h1
      · obtain ⟨t, ht⟩ := mem_iUnion.1 k
        exact h2 (mem_iUnion_of_mem t (trim_flank_subset t ht))
      · have hmid : dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) ''
            midBase (J₀.box κ).F.box (R z) (x.cross J₀ κ) =
          completionSet J₀ J₁ κ R x ∪
            dilation (Real.exp (J₀.e.sign * x.height₀ J₀ κ)) '' (x.cross J₀ κ).trace := image_union _ _ _
        rw [hmid] at k
        rcases k with k | k
        · exact disjoint_left.1 (hd.free i) (mem_image_of_mem φ (rectsub hw)) k
        · exact h3 (cross_subset_path E.ok₀ hκ₀ ok ▸ Or.inr k)
      · rcases closings_subset_hulls E h ok hs k with k | k
        · exact hoff (Or.inl (Or.inl k))
        · exact hoff (Or.inr k)
    have hpre : IsPreconnected (φ '' rect) :=
      rectc.isPreconnected.image _ (c.cont.mono rectsub)
    have h1 := hpre.subset_connectedComponentIn (mem_image_of_mem φ baseR) hG
    have hb : φ ⟨-2, 1/2⟩ ∈ a.region := by
      have h2 : φ ⟨-2, 1/2⟩ ∈ firstPart J₀ J₁ κ phys x := g.first i
      rw [← same] at h2
      exact (connectedComponentIn_subset _ _ h2).1
    intro w hw
    rw [haG] at hb ⊢
    rw [connectedComponentIn_eq hb]
    exact h1 (mem_image_of_mem φ hw)
  refine ⟨c.cont, c.inj, maps, fun w hw => ⟨fun k => ?_, ?_, ?_⟩, fun w hw hre => ?_⟩
  · rw [haG] at k
    refine (connectedComponentIn_subset _ _ k).2 ?_
    rcases g.rails i w hw with k | k
    · exact Or.inl (Or.inl (Or.inr k))
    · exact Or.inl (Or.inr (image_mono (show (x.cross J₀ κ).trace ⊆
        midBase (J₀.box κ).F.box (R z) (x.cross J₀ κ) from subset_union_right) k))
  · have h1 := (c.off w hw).2.1
    rw [ok.goal] at h1
    exact hsg.2.symm ▸ h1
  · have h1 := (c.off w hw).2.2 0 (mem_insert _ _)
    have e : a.f (realPt 0) = x.d.f (realPt 0) := hsg.1
    rw [e]
    exact h1
  · set H : Set ℂ := rect ∩ {w | w.re < 0} with hH
    have Hc : Convex ℝ H := rectc.inter (convex_halfSpace_re_lt _)
    have Hpre : IsPreconnected (φ '' H) :=
      Hc.isPreconnected.image _ (c.cont.mono (inter_subset_left.trans rectsub))
    have baseH : (⟨-2, 1/2⟩ : ℂ) ∈ H := ⟨baseR, show (-2 : ℝ) < 0 by norm_num⟩
    have hsub : φ '' H ⊆ x.d.region \ firstCut J₀ J₁ κ phys x := by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := (g.sides i u hu.1).2 hu.2
      have h2 := connectedComponentIn_subset _ _ h1
      refine ⟨h2.1, ?_⟩
      rintro (k | k)
      · exact h2.2 k
      · exact disjoint_left.1 (g.offHull i) (mem_image_of_mem φ (rectsub hu.1)) (Or.inr k)
    have h2 := Hpre.subset_connectedComponentIn (mem_image_of_mem φ baseH) hsub
    have h3 : φ ⟨-2, 1/2⟩ ∈ firstPart J₀ J₁ κ phys x := g.first i
    have e1 : firstPart J₀ J₁ κ phys x =
        connectedComponentIn (x.d.region \ firstCut J₀ J₁ κ phys x) (φ ⟨-2, 1/2⟩) :=
      connectedComponentIn_eq h3
    rw [← e1, ← same] at h2
    exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left)
      (h2 (mem_image_of_mem φ ⟨hw, hre⟩))

end

end IGBlueprint.Lib.N11_4

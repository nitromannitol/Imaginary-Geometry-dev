import IGBlueprint.Lib.N11_4AcoCut
import IGBlueprint.Lib.N51_3FinCro
import IGBlueprint.Lib.N6_4Reflect
import IGBlueprint.Lib.N11_4RtwChg

/-!
# Node 11.4, `AccessOrder`: the change of the chart on the line

Two situations `Sit a c U K e g`, `Sit b d V K e g` whose flanks match in the open set `Z`.
* `Two.near`: near a point of the line over `Z` the first chart takes the half plane into the region of the second one.
* `Good`, `exists_line`: over an interval with this property the change of the chart extends to the line as a strictly increasing function.
* `Two.fill`: if two points of the line over `insert e K` are seen from one connected part of `Z`, the points between them have this property as well.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Aco

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- Two charts with the same hanging set and matching flanks. -/
structure Two (a b : ChordData) (c d : Side → Curve) (U V K : Set Sph) (e g : Sph) (Z : Region) : Prop where
  A : Sit a c U K e g
  B : Sit b d V K e g
  op : IsOpen Z
  same : ∀ s, OrderedMatch Z (c s) (d s)

/-- A point of the line near which the first chart takes the half plane into the region of the second one. -/
def Good (a b : ChordData) (x : ℝ) : Prop := (∀ᶠ z in 𝓝[half] (realPt x), a.f z ∈ b.region) ∧ a.f (realPt x) ∉ b.region

variable {a b : ChordData} {c d : Side → Curve} {U V K : Set Sph} {e g : Sph} {Z : Region}

theorem half_ne : ∀ {z : Sph}, z ∈ half → z ≠ pole := fun h k => N11_4Rtw.pole_off (k ▸ h)

theorem seg_compact (x y : ℂ) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

/-! ### Strict increase -/

/-- **The change of the chart on an interval of good points.** -/
theorem exists_line (ha : a.good) (hb : b.good) (hg : ∀ x : ℝ, a.f (realPt x) ≠ b.f pole) {α β : ℝ} (hI : ∀ x ∈ Ioo α β, Good a b x) :
    ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Ioo α β) ∧ ∀ x ∈ Ioo α β, b.f (realPt (ψ x)) = a.f (realPt x) ∧
      Tendsto (InverseOn b.f half ∘ a.f) (𝓝[half] (realPt x)) (𝓝 (realPt (ψ x))) := by
  obtain ⟨φ, φc, φe, φh, φS, φd⟩ := chart_change hb.2.1 hb.2.2 ha.2.1.2 (fun z hz => ha.2.1.1.2.2.2.2 z hz.1 fun k => half_ne (ha.2.2 ⟨_, hz.1, rfl⟩) k)
    (S := (fun x : ℝ => realPt x) '' Ioo α β) (by rintro _ ⟨x, -, rfl⟩; exact N7_3Fin.realPt_mem x) (by rintro _ ⟨x, hx, rfl⟩; exact (hI x hx).1)
  set S : Set Sph := (fun x : ℝ => realPt x) '' Ioo α β with hS
  -- on the line
  have key : ∀ x ∈ Ioo α β, ∃ y : ℝ, φ (realPt x) = realPt y := fun x hx => by
    have hm : realPt x ∈ S := ⟨x, hx, rfl⟩
    have e1 : b.f (φ (realPt x)) = a.f (realPt x) := φe (Or.inl hm)
    have h1 : φ (realPt x) ∉ half := fun k => (hI x hx).2 (e1 ▸ hb.2.1.1.2.2.1.mapsTo k)
    rcases N11_4F.boundary_cases (φS hm) h1 with h2 | h2 | ⟨s, y, -, h2⟩
    · exact ⟨0, h2.trans N11_4Rtw.zero_real⟩
    · exact absurd (by rw [← e1, h2]) (hg x)
    · exact ⟨y, h2⟩
  set F : ℂ → ℂ := localCoord φ with hF
  set ψ : ℝ → ℝ := fun x => (F x).re with hψ
  have e1 : ∀ x ∈ Ioo α β, φ (realPt x) = realPt (ψ x) := fun x hx => by
    obtain ⟨y, hy⟩ := key x hx
    show _ = realPt (value (φ (realPt x))).re
    rw [hy]; rfl
  have fin : ∀ x ∈ Ioo α β, ContinuousAt value (φ (realPt x)) := fun x hx => by rw [e1 x hx]; exact N1_1.continuousAt_value _
  -- the domain in the plane
  set W : Set ℂ := {z | z ∈ H ∧ a.f (pt z) ∈ b.region} with hW
  have mW : ∀ {z : ℂ}, z ∈ W → pt z ∈ half ∩ a.f ⁻¹' b.region := fun hz => ⟨⟨_, hz.1, rfl⟩, hz.2⟩
  have nW : ∀ x ∈ Ioo α β, ∃ r > 0, ball (x : ℂ) r ∩ H ⊆ W ∧ ball x r ⊆ Ioo α β := fun x hx => by
    have h1 : ∀ᶠ z : ℂ in 𝓝[H] (x : ℂ), a.f (pt z) ∈ b.region := by
      have : Tendsto pt (𝓝[H] (x : ℂ)) (𝓝[half] (realPt x)) := tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => ⟨z, hz, rfl⟩⟩
      exact this (hI x hx).1
    obtain ⟨r, hr, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    obtain ⟨r', hr', h3⟩ := Metric.isOpen_iff.1 isOpen_Ioo x hx
    exact ⟨min r r', lt_min hr hr', fun z hz => ⟨hz.2, h2 ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩⟩, (ball_subset_ball (min_le_right _ _)).trans h3⟩
  have der : ∀ x ∈ Ioo α β, ∃ m : ℝ, 0 < m ∧ HasDerivAt ψ m x := fun x hx => by
    obtain ⟨r, hr, r1, r2⟩ := nW x hx
    have hd : DifferentiableOn ℂ F (ball (x : ℂ) r ∩ H) := fun z hz => (φd z (mW (r1 hz))).differentiableWithinAt
    have rl : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → z = (z.re : ℂ) ∧ z.re ∈ Ioo α β := fun z hz him => N6_4.ball_real_mem r2 hz him
    have hc : ContinuousOn F (QuantumZipper.Hbar ∩ ball (x : ℂ) r) := by
      rintro z ⟨hz0, hzb⟩
      have hm : pt z ∈ S ∪ (half ∩ a.f ⁻¹' b.region) ∧ ContinuousAt value (φ (pt z)) := by
        rcases (show (0 : ℝ) ≤ z.im from hz0).lt_or_eq with k | k
        · have h1 := mW (r1 ⟨hzb, k⟩)
          refine ⟨Or.inr h1, ?_⟩
          obtain ⟨w, -, hw⟩ := φh h1
          rw [← hw]; exact N1_1.continuousAt_value _
        · obtain ⟨h1, h2⟩ := rl z hzb k.symm
          rw [h1]
          exact ⟨Or.inl ⟨_, h2, rfl⟩, fin _ h2⟩
      have h3 : ContinuousWithinAt (fun z : ℂ => φ (pt z)) (QuantumZipper.Hbar ∩ ball (x : ℂ) r) z := by
        refine (φc (pt z) hm.1).comp OnePoint.continuous_coe.continuousWithinAt ?_
        rintro w ⟨hw0, hwb⟩
        rcases (show (0 : ℝ) ≤ w.im from hw0).lt_or_eq with k | k
        · exact Or.inr (mW (r1 ⟨hwb, k⟩))
        · obtain ⟨h1, h2⟩ := rl w hwb k.symm
          rw [h1]; exact Or.inl ⟨_, h2, rfl⟩
      exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => φ (pt z)) hm.2 h3
    have hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (F z).im = 0 := fun z hz him => by
      obtain ⟨h1, h2⟩ := rl z hz him
      obtain ⟨y, hy⟩ := key _ h2
      rw [h1]
      show (value (φ (realPt z.re))).im = 0
      rw [hy]; exact Complex.ofReal_im y
    obtain ⟨G, hG, hGe, -⟩ := QuantumZipper.CA.exists_reflection_extension (hd.mono fun z hz => ⟨hz.2, hz.1⟩) hc hreal
    have hHb : ∀ z ∈ ball (x : ℂ) r ∩ H, z ∈ QuantumZipper.Hbar ∩ ball (x : ℂ) r := fun z hz => ⟨le_of_lt (show (0 : ℝ) < z.im from hz.2), hz.1⟩
    have Fh : ∀ z ∈ ball (x : ℂ) r ∩ H, pt (F z) = φ (pt z) ∧ F z ∈ H := fun z hz => by
      obtain ⟨w, hw, k⟩ := φh (mW (r1 hz))
      have : F z = w := by show value (φ (pt z)) = w; rw [← k]; rfl
      rw [this]; exact ⟨k, hw⟩
    have hGr : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (G z).im = 0 := fun z hz him => by
      rw [hGe ⟨show (0 : ℝ) ≤ z.im by rw [him], hz⟩]; exact hreal z hz him
    have hGm : MapsTo G (ball (x : ℂ) r ∩ H) H := fun z hz => by rw [hGe (hHb z hz)]; exact (Fh z hz).2
    have hGi : InjOn G (ball (x : ℂ) r ∩ H) := fun z hz w hw k => by
      rw [hGe (hHb z hz), hGe (hHb w hw)] at k
      have h1 : φ (pt z) = φ (pt w) := by rw [← (Fh z hz).1, ← (Fh w hw).1, k]
      have h2 : a.f (pt z) = a.f (pt w) := by
        rw [← φe (Or.inr (mW (r1 hz))), ← φe (Or.inr (mW (r1 hw)))]; exact congrArg b.f h1
      exact OnePoint.coe_injective (ha.2.1.1.2.2.1.injOn ⟨z, hz.2, rfl⟩ ⟨w, hw.2, rfl⟩ h2)
    obtain ⟨m, hm0, hdm⟩ := N4_6PositiveReal.reflected_deriv_positive hr hG hGr hGm hGi
    have hGd : HasDerivAt G (deriv G x) x := (hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have h1 := hGd.real_of_complex
    rw [hdm, Complex.ofReal_re] at h1
    refine ⟨m, hm0, h1.congr_of_eventuallyEq ?_⟩
    have hev : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ ball (x : ℂ) r := (Complex.continuous_ofReal.tendsto x).eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    filter_upwards [hev] with t ht
    show (F t).re = (G t).re
    rw [hGe ⟨show (0 : ℝ) ≤ (t : ℂ).im by simp, ht⟩]
  refine ⟨ψ, strictMonoOn_of_deriv_pos (convex_Ioo α β) (fun x hx => ?_) (fun x hx => ?_), fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨m, -, hm⟩ := der x hx; exact hm.continuousAt.continuousWithinAt
  · obtain ⟨m, m0, hm⟩ := der x (interior_subset hx); rw [hm.deriv]; exact m0
  · rw [← e1 x hx]; exact φe (Or.inl ⟨x, hx, rfl⟩)
  · have h1 : Tendsto φ (𝓝[half ∩ a.f ⁻¹' b.region] (realPt x)) (𝓝 (φ (realPt x))) :=
      (φc _ (Or.inl ⟨x, hx, rfl⟩)).tendsto.mono_left (nhdsWithin_mono _ subset_union_right)
    have h2 : 𝓝[half] (realPt x) ≤ 𝓝[half ∩ a.f ⁻¹' b.region] (realPt x) :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.2 (eventually_mem_nhdsWithin.and (hI x hx).1))
    rw [← e1 x hx]
    refine (h1.mono_left h2).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin, (hI x hx).1] with z hz hz'
    obtain ⟨h5, h6⟩ := N14_1.inverseOn_spec (f := b.f) (K := half) (y := a.f z) hz'
    exact hb.2.1.1.2.2.1.injOn (φh ⟨hz, hz'⟩) h5 ((φe (Or.inr ⟨hz, hz'⟩)).trans h6.symm)

/-! ### Good points -/

namespace Two
variable (h : Two a b c d U V K e g Z)
include h

theorem symm : Two b a d c V U K e g Z := ⟨h.B, h.A, h.op, fun s => IGBlueprint.Lib.N11_4Rtw.match_symm (h.same s)⟩

theorem goal_ne (x : ℝ) : a.f (realPt x) ≠ b.f pole := fun k => h.A.not_goal x (k.trans h.B.goal)

/-- The values of the first chart near a point of the line. -/
theorem lim (x : ℝ) : Tendsto a.f (𝓝[half] (realPt x)) (𝓝 (a.f (realPt x))) :=
  (h.A.cont _ (N7_3Fin.realPt_mem x)).tendsto.mono_left (nhdsWithin_mono _ subset_closure)

theorem inU {z : Sph} (hz : z ∈ half) : a.f z ∈ U ∧ a.f z ∉ K := by
  have : a.f z ∈ a.region := ⟨z, hz, rfl⟩
  rwa [h.A.reg] at this

/-- A point over the hanging set, other than `e`. -/
theorem good_K {x : ℝ} (hx : a.f (realPt x) ∈ K) (hne : a.f (realPt x) ≠ e) : Good a b x := by
  have hV : a.f (realPt x) ∈ V := (h.B.hangs hx).resolve_right hne
  refine ⟨?_, fun k => by rw [h.B.reg] at k; exact k.2 hx⟩
  filter_upwards [h.lim x ((Bet.open h.B.bet).mem_nhds hV), eventually_mem_nhdsWithin] with z h1 h2
  rw [h.B.reg]; exact ⟨h1, (h.inU h2).2⟩

/-- **A point of the line over `Z` is good.** -/
theorem near {x : ℝ} (hx : a.f (realPt x) ∈ Z) : Good a b x := by
  by_cases hc : a.f (realPt x) ∈ cur c
  · have h1 := same_side h.A.bet h.B.bet h.op h.same hc hx
    refine ⟨?_, h.B.cur_off ((cur_match h.same hx).1 hc)⟩
    have h2 : Tendsto a.f (𝓝[half] (realPt x)) (𝓝[half] (a.f (realPt x))) := tendsto_nhdsWithin_iff.2
      ⟨h.lim x, eventually_mem_nhdsWithin.mono fun z hz => h.A.good.2.2 ⟨z, hz, rfl⟩⟩
    filter_upwards [h2 h1, eventually_mem_nhdsWithin] with z h3 h4
    rw [h.B.reg]; exact ⟨h3.1 (h.inU h4).1, (h.inU h4).2⟩
  · have h1 := (h.A.val x).resolve_left hc
    have hne : a.f (realPt x) ≠ e := fun k => hc (k ▸ h.A.ends_cur.1)
    exact h.good_K (h1.resolve_left hne) hne

/-- Near a point of the line over `Z` there are only such points. -/
theorem ball_Z {x : ℝ} (hx : a.f (realPt x) ∈ Z) : ∃ ε > 0, ∀ y ∈ Ioo (x - ε) (x + ε), a.f (realPt y) ∈ Z := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (h.op.preimage h.A.line_cont) x hx
  exact ⟨ε, hε, fun y hy => h1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])⟩

/-- **The points between two points over the hanging set, seen from one connected part of `Z`, are good.** -/
theorem fill {O : Set ℂ} (hO : IsPreconnected O) (hOZ : O ⊆ H ∩ (a.f ∘ pt) ⁻¹' Z) {x x' : ℝ} (hx : a.f (realPt x) ∈ Z) (hx' : a.f (realPt x') ∈ Z)
    (nx : (𝓝[O] (x : ℂ)).NeBot) (nx' : (𝓝[O] (x' : ℂ)).NeBot) (hK : a.f (realPt x) ∈ insert e K) (hK' : a.f (realPt x') ∈ insert e K)
    {z₀ : ℝ} (h1 : x < z₀) (h2 : z₀ < x') : Good a b z₀ := by
  have hz₀ := h.A.mid hK hK' h1.le h2.le
  by_cases hne : a.f (realPt z₀) = e
  swap; · exact h.good_K (hz₀.resolve_left hne) hne
  refine ⟨?_, h.B.K_off hz₀⟩
  by_contra hcon
  -- the part of the half plane which goes into `V`
  set W : Set ℂ := {z | z ∈ H ∧ a.f (pt z) ∈ V} with hW
  have cf : ContinuousOn (fun z : ℂ => a.f (pt z)) H := (h.A.cont.mono subset_closure).comp OnePoint.continuous_coe.continuousOn fun z hz => ⟨z, hz, rfl⟩
  have Wo : IsOpen W := cf.isOpen_inter_preimage N1_1.isOpen_H (Bet.open h.B.bet)
  have disc : ∀ y : ℝ, a.f (realPt y) ∈ Z → ∃ r > 0, ball (y : ℂ) r ∩ H ⊆ W := fun y hy => by
    have h3 : ∀ᶠ z : ℂ in 𝓝[H] (y : ℂ), a.f (pt z) ∈ b.region := by
      have : Tendsto pt (𝓝[H] (y : ℂ)) (𝓝[half] (realPt y)) := tendsto_nhdsWithin_iff.2
        ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun z hz => ⟨z, hz, rfl⟩⟩
      exact this (h.near hy).1
    obtain ⟨r, hr, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
    exact ⟨r, hr, fun z hz => ⟨hz.2, (h.B.reg.subset (h4 hz)).1⟩⟩
  obtain ⟨r, hr, r1⟩ := disc x hx
  obtain ⟨r', hr', r1'⟩ := disc x' hx'
  have pick : ∀ (y s : ℝ), 0 < s → (𝓝[O] (y : ℂ)).NeBot → ∃ o ∈ O, o ∈ ball (y : ℂ) s := fun y s hs hn => by
    obtain ⟨o, ho⟩ := (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds (y : ℂ) hs)) : O ∩ ball (y : ℂ) s ∈ 𝓝[O] (y : ℂ)) |> hn.nonempty_of_mem
    exact ⟨o, ho.1, ho.2⟩
  obtain ⟨o, ho, ho1⟩ := pick x r hr nx
  obtain ⟨o', ho', ho1'⟩ := pick x' r' hr' nx'
  have OW : O ⊆ W := fun w hw => by
    refine ⟨(hOZ hw).1, Bet.max h.B.bet (S := (fun z : ℂ => a.f (pt z)) '' O) (hO.image _ (cf.mono fun z hz => (hOZ hz).1)) ?_ (u := a.f (pt o)) ⟨o, ho, rfl⟩
      (r1 ⟨ho1, (hOZ ho).1⟩).2 ⟨w, hw, rfl⟩⟩
    rintro _ ⟨z, hz, rfl⟩
    have h3 := h.inU (z := pt z) ⟨z, (hOZ hz).1, rfl⟩
    exact ⟨(Bet.sub h.A.bet h3.1).1, fun k => (Bet.sub h.A.bet h3.1).2 ((cur_match h.same (hOZ hz).2).2 k)⟩
  -- a path in `W` from `x` to `x'`
  have hj : JoinedIn W o o' := by
    have h3 : IsPreconnected (connectedComponentIn W o) := isPreconnected_connectedComponentIn
    have h4 := (Wo.connectedComponentIn (x := o)).isConnected_iff_isPathConnected.1 ⟨⟨o, mem_connectedComponentIn (OW ho)⟩, h3⟩
    exact (h4.joinedIn o (mem_connectedComponentIn (OW ho)) o' (hO.subset_connectedComponentIn ho OW ho')).mono (connectedComponentIn_subset _ _)
  obtain ⟨γ, hγ⟩ := hj
  set M : Set ℂ := segment ℝ (x : ℂ) o ∪ range γ ∪ segment ℝ o' (x' : ℂ) with hM
  have Mc : IsCompact M := ((seg_compact _ _).union (isCompact_range γ.continuous)).union (seg_compact _ _)
  have Mp : IsPreconnected M := ((convex_segment _ _).isPreconnected.union o (right_mem_segment _ _ _) (mem_range.2 ⟨0, γ.source⟩) (isPreconnected_range γ.continuous)).union o'
    (Or.inr (mem_range.2 ⟨1, γ.target⟩)) (left_mem_segment _ _ _) (convex_segment _ _).isPreconnected
  have xM : (x : ℂ) ∈ M := Or.inl (Or.inl (left_mem_segment _ _ _))
  have xM' : (x' : ℂ) ∈ M := Or.inr (right_mem_segment _ _ _)
  have seg : ∀ (y : ℝ) (s : ℝ) (q : ℂ), 0 < s → ball (y : ℂ) s ∩ H ⊆ W → q ∈ ball (y : ℂ) s → q ∈ H → ∀ w ∈ segment ℝ (y : ℂ) q, w = y ∨ w ∈ W := by
    intro y s q hs hsW hq hqH w hw
    have hb := (convex_ball (y : ℂ) s).segment_subset (mem_ball_self hs) hq hw
    obtain ⟨t, t', ht, ht', htt, rfl⟩ := hw
    rcases ht'.eq_or_lt with k | k
    · left
      rw [← k, add_zero] at htt
      rw [← k, htt]; simp
    · refine Or.inr (hsW ⟨hb, ?_⟩)
      show 0 < (t • (y : ℂ) + t' • q).im
      have h3 : 0 < q.im := hqH
      simp only [Complex.real_smul, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, zero_add]
      positivity
  have MW : ∀ w ∈ M, w = x ∨ w = x' ∨ w ∈ W := by
    rintro w ((hw | ⟨t, rfl⟩) | hw)
    · exact (seg x r o hr r1 ho1 (hOZ ho).1 w hw).imp id Or.inr
    · exact Or.inr (Or.inr (hγ t))
    · rw [segment_symm] at hw; exact Or.inr (seg x' r' o' hr' r1' ho1' (hOZ ho').1 w hw)
  have M0 : ∀ w ∈ M, 0 ≤ w.im := fun w hw => by
    rcases MW w hw with rfl | rfl | k
    · simp
    · simp
    · exact le_of_lt (show (0 : ℝ) < w.im from k.1)
  have Mr : ∀ t : ℝ, (t : ℂ) ∈ M → t = x ∨ t = x' := fun t ht => by
    rcases MW _ ht with k | k | k
    · exact Or.inl (Complex.ofReal_injective k)
    · exact Or.inr (Complex.ofReal_injective k)
    · exact absurd (show (0 : ℝ) < (t : ℂ).im from k.1) (by simp)
  have zM : (z₀ : ℂ) ∉ M := fun k => (Mr z₀ k).elim h1.ne' h2.ne
  obtain ⟨R, hR⟩ : ∃ R, ∀ z ∈ M, ‖z‖ < R := by
    obtain ⟨C, hC⟩ := Mc.isBounded.exists_norm_le
    exact ⟨C + 1, fun z hz => (hC z hz).trans_lt (by linarith)⟩
  -- a point near `z₀` which does not go into `V`
  obtain ⟨ρ, hρ, ρM⟩ := Metric.isOpen_iff.1 Mc.isClosed.isOpen_compl (z₀ : ℂ) zM
  obtain ⟨q, hq, hqH, hqV⟩ : ∃ q ∈ ball (z₀ : ℂ) ρ, q ∈ H ∧ a.f (pt q) ∉ V := by
    by_contra hno
    apply hcon
    have h3 : (pt '' ball (z₀ : ℂ) ρ) ∈ 𝓝 (realPt z₀) := (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨_, mem_ball_self hρ, rfl⟩
    filter_upwards [nhdsWithin_le_nhds h3, eventually_mem_nhdsWithin] with z h4 h5
    obtain ⟨w, hw, rfl⟩ := h4
    have h6 : w ∈ H := by obtain ⟨w', hw', k⟩ := h5; exact OnePoint.coe_injective k ▸ hw'
    rw [h.B.reg]
    exact ⟨by_contra fun k => hno ⟨w, hw, h6, k⟩, (h.inU h5).2⟩
  -- its component below the path
  have qM : q ∈ H \ M := ⟨hqH, ρM hq⟩
  have oHM : IsOpen (H \ M) := N1_1.isOpen_H.sdiff Mc.isClosed
  set D := connectedComponentIn (H \ M) q with hD
  have Dsub : D ⊆ H \ M := connectedComponentIn_subset _ _
  have qD : q ∈ D := mem_connectedComponentIn qM
  set S₀ := D ∪ segment ℝ (z₀ : ℂ) q with hS₀
  have S₀p : IsPreconnected S₀ := isPreconnected_connectedComponentIn.union q qD (right_mem_segment _ _ _) (convex_segment _ _).isPreconnected
  have S₀z : (z₀ : ℂ) ∈ S₀ := Or.inr (left_mem_segment _ _ _)
  have S₀d : Disjoint S₀ M := disjoint_left.2 fun w hw => hw.elim (fun k => (Dsub k).2) fun k => ρM ((convex_ball _ _).segment_subset (mem_ball_self hρ) hq k)
  have S₀0 : ∀ w ∈ S₀, 0 ≤ w.im := fun w hw => by
    rcases hw with k | k
    · exact le_of_lt (show (0 : ℝ) < w.im from (Dsub k).1)
    · have hc : Convex ℝ {w : ℂ | 0 ≤ w.im} := convex_halfSpace_im_ge 0
      exact hc.segment_subset (show (0 : ℝ) ≤ (z₀ : ℂ).im by simp) (le_of_lt (show (0 : ℝ) < q.im from hqH)) k
  have DR : ∀ w ∈ D, ‖w‖ < R := fun w hw => N51_3Fin.cross Mc Mp M0 xM xM' h1 h2 S₀p S₀0 S₀z S₀d hR (Or.inl hw)
  -- the line under the path
  have Dline : ∀ t : ℝ, (t : ℂ) ∈ closure D → t ∈ Icc x x' := fun t ht => by
    by_contra hn
    have tM : (t : ℂ) ∉ M := fun k => hn (by rcases Mr t k with rfl | rfl; exacts [⟨le_rfl, (h1.trans h2).le⟩, ⟨(h1.trans h2).le, le_rfl⟩])
    obtain ⟨T, T1, T2, T3, t', T4, T5⟩ : ∃ T : Set ℝ, IsPreconnected T ∧ t ∈ T ∧ (∀ s ∈ T, s ≠ x ∧ s ≠ x') ∧ ∃ t' ∈ T, R ≤ |t'| := by
      rcases not_and_or.1 hn with k | k
      · have k := not_le.1 k
        exact ⟨Iic t, isPreconnected_Iic, self_mem_Iic, fun s hs => ⟨((show s ≤ t from hs).trans_lt k).ne, ((show s ≤ t from hs).trans_lt (k.trans (h1.trans h2))).ne⟩,
          min t (-|R|), mem_Iic.2 (min_le_left _ _), by
            have h3 : min t (-|R|) ≤ -|R| := min_le_right _ _
            rw [abs_of_nonpos (h3.trans (by linarith [abs_nonneg R]))]; linarith [le_abs_self R]⟩
      · have k := not_le.1 k
        exact ⟨Ici t, isPreconnected_Ici, self_mem_Ici, fun s hs => ⟨((h1.trans h2).trans (k.trans_le hs)).ne', (k.trans_le hs).ne'⟩,
          max t |R|, mem_Ici.2 (le_max_left _ _), by
            have h3 : |R| ≤ max t |R| := le_max_right _ _
            rw [abs_of_nonneg ((abs_nonneg R).trans h3)]; linarith [le_abs_self R]⟩
    have h3 : IsPreconnected (insert (t : ℂ) D ∪ segment ℝ (z₀ : ℂ) q ∪ Complex.ofReal '' T) := by
      refine ((isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset ht subset_closure)).union q (Or.inr qD) (right_mem_segment _ _ _)
        (convex_segment _ _).isPreconnected).union (t : ℂ) (Or.inl (Or.inl rfl)) ⟨t, T2, rfl⟩ (T1.image _ Complex.continuous_ofReal.continuousOn)
    have h4 := N51_3Fin.cross Mc Mp M0 xM xM' h1 h2 h3 ?_ (Or.inl (Or.inr (left_mem_segment _ _ _))) ?_ hR (w := (t' : ℂ)) (Or.inr ⟨t', T4, rfl⟩)
    · rw [Complex.norm_real, Real.norm_eq_abs] at h4; linarith
    · rintro w (((rfl | k) | k) | k)
      · simp
      · exact S₀0 w (Or.inl k)
      · exact S₀0 w (Or.inr k)
      · obtain ⟨s, -, rfl⟩ := k; simp
    · rw [disjoint_left]
      rintro w (((rfl | k) | k) | k)
      · exact tM
      · exact disjoint_left.1 S₀d (Or.inl k)
      · exact disjoint_left.1 S₀d (Or.inr k)
      · obtain ⟨s, hs, rfl⟩ := k; exact fun k => (Mr s k).elim (T3 s hs).1 (T3 s hs).2
  -- the image of the component
  set A : Set Sph := (fun z : ℂ => a.f (pt z)) '' D with hA
  have clH : closure D ⊆ {z : ℂ | 0 ≤ z.im} := closure_minimal (fun w hw => le_of_lt (show (0 : ℝ) < w.im from (Dsub hw).1)) (isClosed_le continuous_const Complex.continuous_im)
  have clm : ∀ w ∈ closure D, pt w ∈ closure half := fun w hw => by
    rcases (show (0 : ℝ) ≤ w.im from clH hw).lt_or_eq with k | k
    · exact subset_closure ⟨w, k, rfl⟩
    · rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [← k])]; exact N7_3Fin.realPt_mem _
  have Do : IsOpen D := oHM.connectedComponentIn
  have Ao : IsOpen A := by
    have h3 := h.A.good.2.1
    rw [hA, show (fun z : ℂ => a.f (pt z)) = a.f ∘ pt from rfl, image_comp]
    exact IGBlueprint.Lib.N11_4.isOpen_image_uniform h3 h.A.good.2.2 (image_mono fun z hz => (Dsub hz).1) (OnePoint.isOpenEmbedding_coe.isOpenMap _ Do)
  have Dcl : IsCompact (closure D) := (Metric.isBounded_iff_subset_closedBall 0 |>.2 ⟨R, fun w hw => by rw [mem_closedBall_zero_iff]; exact (DR w hw).le⟩).isCompact_closure
  have Acl : closure A ⊆ (fun z : ℂ => a.f (pt z)) '' closure D :=
    closure_minimal (image_mono subset_closure) (Dcl.image_of_continuousOn (h.A.cont.comp OnePoint.continuous_coe.continuousOn clm)).isClosed
  have Af : ∀ p ∈ closure A, p ∉ A → p ∈ V ∨ p = e := by
    intro p hp hpA
    obtain ⟨w, hw, rfl⟩ := Acl hp
    have hwD : w ∉ D := fun k => hpA ⟨w, k, rfl⟩
    rcases (show (0 : ℝ) ≤ w.im from clH hw).lt_or_eq with k | k
    · -- on the path
      have wM : w ∈ M := by
        by_contra hn
        have h3 : w ∈ H \ M := ⟨k, hn⟩
        obtain ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.1 hw _ ((oHM.connectedComponentIn (x := w)).mem_nhds (mem_connectedComponentIn h3))
        have h4 : connectedComponentIn (H \ M) w = D := (connectedComponentIn_eq hv).trans (connectedComponentIn_eq hv').symm
        exact hwD (h4 ▸ mem_connectedComponentIn h3)
      rcases MW w wM with rfl | rfl | k'
      · simp at k
      · simp at k
      · exact Or.inl k'.2
    · have e1 : w = (w.re : ℂ) := Complex.ext rfl (by simp [← k])
      rw [e1] at hw
      have h3 := h.A.mid hK hK' (Dline _ hw).1 (Dline _ hw).2
      show a.f (pt w) ∈ V ∨ a.f (pt w) = e
      rw [e1]
      exact h3.elim Or.inr fun k => (h.B.hangs k).elim Or.inl Or.inr
  have hC := Bet.punct h.B.bet h.B.ends_cur.1
  have hsub : Vᶜ \ {e} ⊆ A := by
    refine hC.subset_of_closure_inter_subset Ao ⟨a.f (pt q), ⟨hqV, fun k => ?_⟩, ⟨q, qD, rfl⟩⟩ ?_
    · exact h.A.ends_off.1 (mem_singleton_iff.1 k ▸ h.A.good.2.2 ⟨pt q, ⟨q, hqH, rfl⟩, rfl⟩)
    · rintro p ⟨hp, hpC⟩
      by_contra hpA
      exact (Af p hp hpA).elim hpC.1 hpC.2
  obtain ⟨w, hw, k⟩ := hsub ⟨fun k => (Bet.sub h.B.bet k).2 h.B.ends_cur.2, fun k => h.A.ne_ends k.symm⟩
  exact h.A.ends_off.2 (k ▸ h.A.good.2.2 ⟨pt w, ⟨w, (Dsub hw).1, rfl⟩, rfl⟩)

end Two

end IGBlueprint.Lib.N11_4Aco

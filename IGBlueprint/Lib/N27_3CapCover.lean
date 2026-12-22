import IGBlueprint.Lib.N27_3CapImage
import IGBlueprint.Lib.N5_2MappedNest
import IGBlueprint.Lib.N27_4MushroomCap

/-! Countably many nests cover every long arm: the countable reduction in the
launch step of node 27.3. A fixed list of admissible nests is chosen once, and
every compact arm seen through any real-analytic collar map lies in the inner
cap of a listed nest whose outer cap stays inside the image of the collar. -/

set_option autoImplicit false
noncomputable section
open Set Topology Complex

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2

/-- The interior of the closed cap relative to the closed half-plane. -/
def capRel (C : Cap) : Set ℂ := points C.inside ∪ Complex.ofReal '' Ioo C.l C.r

def upperClosed : Set ℂ := {z | 0 ≤ z.im}

theorem isClosed_upperClosed : IsClosed upperClosed :=
  isClosed_le continuous_const Complex.continuous_im

theorem points_subset_H {C : Cap} (hC : C.valid) : points C.inside ⊆ H :=
  fun _ hz => inside_le_hWin hC hz

theorem capRel_subset_upperClosed {C : Cap} (hC : C.valid) : capRel C ⊆ upperClosed := by
  rintro z (hz | ⟨x, -, rfl⟩)
  · exact (show 0 < z.im from points_subset_H hC hz).le
  · exact le_of_eq (Complex.ofReal_im x).symm

/-- The closed cap lies in the open half-plane and its flat. -/
theorem closure_points_subset {C : Cap} (hC : C.valid) :
    closure (points C.inside) ⊆ H ∪ Complex.ofReal '' Icc C.l C.r := by
  intro z hz
  have h1 : pt z ∈ closure (onSphere C.inside) := by
    rw [closed_cap_image hC]
    exact ⟨z, hz, rfl⟩
  rw [closure_eq_self_union_frontier, frontier_of_valid hC] at h1
  rcases h1 with h1 | h1 | ⟨x, hx, hxz⟩
  · obtain ⟨a, ha, he⟩ := h1
    have : a = z := OnePoint.coe_injective he
    exact Or.inl (points_subset_H hC (this ▸ ha))
  · obtain ⟨hcross, γ, hγc, hγi, hγedge, -, -, -⟩ := hC.2.2.1
    have hpγc : ContinuousOn (pt ∘ γ) unitInterval :=
      OnePoint.continuous_coe.continuousOn.comp hγc (mapsTo_univ _ _)
    let q : RawCurve := ⟨fun u => pt (γ u), continuousOn_iff_continuous_restrict.1 hpγc⟩
    have hq : Function.Injective q := fun s u he =>
      Subtype.ext (hγi s.2 u.2 (OnePoint.coe_injective he))
    have hqe : Curve.ofFun (pt ∘ γ) = Curve.ofRaw q := N1_2.ofFun_eq_ofRaw fun _ => rfl
    have h2 := h1
    rw [hγedge, trace_ofFun_closed (γ := pt ∘ γ) hpγc] at h2
    obtain ⟨s, hs, he⟩ := h2
    have hsz : γ s = z := OnePoint.coe_injective he
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · have h := hC.2.2.2.1
      rw [hγedge, hqe, N4_3Rep.start_ofRaw] at h
      have hγ0 : γ 0 = (C.l : ℂ) := OnePoint.coe_injective h
      refine Or.inr ⟨C.l, ⟨le_rfl, (hC.1.trans hC.2.1).le⟩, ?_⟩
      rw [← hsz, ← h0, hγ0]
    rcases eq_or_lt_of_le hs.2 with h9 | h9
    · have h := hC.2.2.2.2.1
      rw [hγedge, hqe, N4_3Rep.finish_ofRaw] at h
      have hγ1 : γ 1 = (C.r : ℂ) := OnePoint.coe_injective h
      refine Or.inr ⟨C.r, ⟨(hC.1.trans hC.2.1).le, le_rfl⟩, ?_⟩
      rw [← hsz, h9, hγ1]
    have h : pt (γ s) ∈ C.edge.openTrace := by
      rw [hγedge, hqe, N4_5B.openTrace_ofRaw hq]
      exact ⟨⟨s, h0.le, h9.le⟩, ⟨h0, h9⟩, rfl⟩
    have h' : C.edge.openTrace ⊆ half := hcross.2.1
    obtain ⟨a, ha, he⟩ := h' h
    have : a = γ s := OnePoint.coe_injective he
    exact Or.inl (hsz ▸ this ▸ ha)
  · exact Or.inr ⟨x, hx, OnePoint.coe_injective hxz⟩

/-- The relative interior of a cap is relatively open in the closed half-plane. -/
theorem capRel_relOpen {C : Cap} (hC : C.valid) {z : ℂ} (hz : z ∈ capRel C) :
    ∃ ε > 0, Metric.ball z ε ∩ upperClosed ⊆ capRel C := by
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  rcases hz with hz | ⟨x, hx, rfl⟩
  · obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 C.inside.isOpen z hz
    exact ⟨ε, hε, fun w hw => Or.inl (h hw.1)⟩
  -- the edge stays away from an interior flat point
  have hxe : pt (x : ℂ) ∉ C.edge.trace := by
    intro hmem
    obtain ⟨hcross, γ, hγc, hγi, hγedge, -, -, -⟩ := hC.2.2.1
    have hpγc : ContinuousOn (pt ∘ γ) unitInterval :=
      OnePoint.continuous_coe.continuousOn.comp hγc (mapsTo_univ _ _)
    let q : RawCurve := ⟨fun u => pt (γ u), continuousOn_iff_continuous_restrict.1 hpγc⟩
    have hq : Function.Injective q := fun s u he =>
      Subtype.ext (hγi s.2 u.2 (OnePoint.coe_injective he))
    have hqe : Curve.ofFun (pt ∘ γ) = Curve.ofRaw q := N1_2.ofFun_eq_ofRaw fun _ => rfl
    rw [hγedge, trace_ofFun_closed (γ := pt ∘ γ) hpγc] at hmem
    obtain ⟨s, hs, he⟩ := hmem
    have hsz : γ s = (x : ℂ) := OnePoint.coe_injective he
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · have h := hC.2.2.2.1
      rw [hγedge, hqe, N4_3Rep.start_ofRaw] at h
      have hγ0 : γ 0 = (C.l : ℂ) := OnePoint.coe_injective h
      rw [← h0, hγ0] at hsz
      exact hx.1.ne (Complex.ofReal_injective hsz)
    rcases eq_or_lt_of_le hs.2 with h9 | h9
    · have h := hC.2.2.2.2.1
      rw [hγedge, hqe, N4_3Rep.finish_ofRaw] at h
      have hγ1 : γ 1 = (C.r : ℂ) := OnePoint.coe_injective h
      rw [h9, hγ1] at hsz
      exact hx.2.ne (Complex.ofReal_injective hsz).symm
    have h : pt (γ s) ∈ C.edge.openTrace := by
      rw [hγedge, hqe, N4_5B.openTrace_ofRaw hq]
      exact ⟨⟨s, h0.le, h9.le⟩, ⟨h0, h9⟩, rfl⟩
    have h' : C.edge.openTrace ⊆ half := hcross.2.1
    obtain ⟨a, ha, he⟩ := h' h
    have : a = γ s := OnePoint.coe_injective he
    have hpos : 0 < (γ s).im := this ▸ ha
    rw [hsz, Complex.ofReal_im] at hpos
    exact lt_irrefl _ hpos
  have hEc : IsClosed C.edge.trace := by
    obtain ⟨-, γ, hγc, -, hγedge, -, -, -⟩ := hC.2.2.1
    have hpγc : ContinuousOn (pt ∘ γ) unitInterval :=
      OnePoint.continuous_coe.continuousOn.comp hγc (mapsTo_univ _ _)
    rw [hγedge, trace_ofFun_closed (γ := pt ∘ γ) hpγc]
    exact (isCompact_Icc.image_of_continuousOn hpγc).isClosed
  have hopen : IsOpen {w : ℂ | pt w ∉ C.edge.trace} :=
    (hEc.preimage OnePoint.continuous_coe).isOpen_compl
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hopen (x : ℂ) hxe
  refine ⟨ε, hε, fun w hw => ?_⟩
  set B : Set ℂ := Metric.ball (x : ℂ) ε ∩ H with hB
  have hBc : IsPreconnected B :=
    ((convex_ball (x : ℂ) ε).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hxcl : (x : ℂ) ∈ closure (points C.inside) := by
    have h1 : pt (x : ℂ) ∈ closure (onSphere C.inside) :=
      realPt_mem_closure hC (Ioo_subset_Icc_self hx)
    rw [closed_cap_image hC] at h1
    obtain ⟨a, ha, he⟩ := h1
    exact (OnePoint.coe_injective he) ▸ ha
  obtain ⟨y, hy, hyi⟩ := mem_closure_iff.1 hxcl _ Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hyB : y ∈ B := ⟨hy, points_subset_H hC hyi⟩
  have hBsub : pt '' B ⊆ onSphere C.inside := by
    obtain ⟨z₀, hz₀, hI⟩ := hC.2.2.2.2.2.1
    have hBA : pt '' B ⊆ half \ C.edge.trace := by
      rintro _ ⟨w', hw', rfl⟩
      exact ⟨⟨w', hw'.2, rfl⟩, h hw'.1⟩
    have hyI : pt y ∈ connectedComponentIn (half \ C.edge.trace) z₀ := by
      rw [← hI]
      exact ⟨y, hyi, rfl⟩
    rw [hI, connectedComponentIn_eq hyI]
    exact (hBc.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hyB) hBA
  rcases lt_or_eq_of_le (show 0 ≤ w.im from hw.2) with hw' | hw'
  · left
    obtain ⟨a, ha, he⟩ := hBsub ⟨w, ⟨hw.1, hw'⟩, rfl⟩
    exact (OnePoint.coe_injective he) ▸ ha
  · right
    have hwre : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← hw'])
    refine ⟨w.re, ?_, hwre.symm⟩
    have hbd : ∀ t : ℝ, dist (t : ℂ) (x : ℂ) < ε → t ≠ C.l ∧ t ≠ C.r := by
      intro t ht
      have hn := h ht
      constructor <;> rintro rfl <;> apply hn
      · have h1 := hC.2.2.2.1
        change realPt C.l ∈ C.edge.trace
        rw [← h1]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · have h1 := hC.2.2.2.2.1
        change realPt C.r ∈ C.edge.trace
        rw [← h1]
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hre : dist (w.re : ℂ) (x : ℂ) < ε := by
      rw [← hwre]
      exact hw.1
    have habs : |w.re - x| < ε := by
      rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hre
    have hmiss : ∀ e : ℝ, e = C.l ∨ e = C.r → ¬ |e - x| < ε := by
      intro e he hlt
      have := hbd e (by
        rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])
      exact he.elim this.1 this.2
    obtain ⟨ha1, ha2⟩ := abs_lt.1 habs
    refine ⟨?_, ?_⟩
    · by_contra hc
      rw [not_lt] at hc
      exact hmiss C.l (Or.inl rfl) (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.1]⟩)
    · by_contra hc
      rw [not_lt] at hc
      exact hmiss C.r (Or.inr rfl) (abs_lt.2 ⟨by linarith [hx.2], by linarith [hx.2]⟩)

theorem isCompact_closure_points {C : Cap} (hC : C.valid) :
    IsCompact (closure (points C.inside)) := by
  have h1 : IsCompact (closure (onSphere C.inside)) :=
    isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
  rw [closed_cap_image hC] at h1
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.2 h1

/-! ### The countable list -/

abbrev BallCode := Finset ((ℚ × ℚ) × ℚ)

def ballUnion (b : BallCode) : Set ℂ :=
  ⋃ p ∈ b, Metric.ball (⟨p.1.1, p.1.2⟩ : ℂ) p.2

theorem isOpen_ballUnion (b : BallCode) : IsOpen (ballUnion b) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

/-- A compact set is fitted by rational balls inside a relatively open set. -/
theorem exists_ballUnion {K S : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S)
    (hS : ∀ z ∈ S, ∃ ε > 0, Metric.ball z ε ∩ upperClosed ⊆ S) :
    ∃ b : BallCode, K ⊆ ballUnion b ∧ closure (ballUnion b ∩ upperClosed) ⊆ S := by
  have key : ∀ z ∈ K, ∃ p : (ℚ × ℚ) × ℚ, z ∈ Metric.ball (⟨p.1.1, p.1.2⟩ : ℂ) p.2 ∧
      Metric.closedBall (⟨p.1.1, p.1.2⟩ : ℂ) p.2 ∩ upperClosed ⊆ S := by
    intro z hz
    obtain ⟨ε, hε, h⟩ := hS z (hKS hz)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 16 < z.re + ε / 16 by linarith)
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show z.im - ε / 16 < z.im + ε / 16 by linarith)
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    have hd : dist z (⟨a, c⟩ : ℂ) < ε / 4 := by
      rw [Complex.dist_eq]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |(z - ⟨a, c⟩ : ℂ).re| < ε / 16 := by
        rw [Complex.sub_re, abs_lt]
        constructor <;> simp only <;> linarith
      have h2 : |(z - ⟨a, c⟩ : ℂ).im| < ε / 16 := by
        rw [Complex.sub_im, abs_lt]
        constructor <;> simp only <;> linarith
      linarith
    refine ⟨((a, c), ρ), ?_, ?_⟩
    · exact Metric.mem_ball.2 (hd.trans hρ1)
    · rintro w ⟨hw, hwu⟩
      refine h ⟨?_, hwu⟩
      rw [Metric.mem_ball]
      have h3 := Metric.mem_closedBall.1 hw
      have h4 := dist_triangle w (⟨a, c⟩ : ℂ) z
      rw [dist_comm (⟨a, c⟩ : ℂ) z] at h4
      simp only at h3
      linarith
  choose p hp1 hp2 using key
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun z : K => Metric.ball (⟨(p z z.2).1.1, (p z z.2).1.2⟩ : ℂ) (p z z.2).2)
    (fun _ => Metric.isOpen_ball)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hp1 z hz⟩)
  refine ⟨t.image fun z : K => p z.1 z.2, ?_, ?_⟩
  · intro w hw
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (ht hw)
    exact mem_iUnion₂.2 ⟨p z z.2, Finset.mem_image_of_mem (fun z : K => p z.1 z.2) hz, hwz⟩
  · have hcl : IsClosed (⋃ z ∈ t,
        Metric.closedBall (⟨(p z z.2).1.1, (p z z.2).1.2⟩ : ℂ) (p z z.2).2 ∩ upperClosed) :=
      t.finite_toSet.isClosed_biUnion fun _ _ =>
        Metric.isClosed_closedBall.inter isClosed_upperClosed
    refine (closure_minimal ?_ hcl).trans (iUnion₂_subset fun z _ => hp2 z z.2)
    rintro w ⟨hw, hwu⟩
    obtain ⟨q, hq, hwq⟩ := mem_iUnion₂.1 hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
    exact mem_iUnion₂.2 ⟨z, hz, Metric.ball_subset_closedBall hwq, hwu⟩

/-- A nest fitting one pair of rational codes. -/
def FitsCodes (b d : BallCode) (N : Nest) : Prop :=
  N.valid ∧ closure (ballUnion b ∩ upperClosed) ⊆ capRel N.inner ∧
    closure (points N.outer.inside) ⊆ ballUnion d

/-- The listed nests: one for every admissible pair of codes. -/
def listedNests : Set Nest :=
  ⋃ c : BallCode × BallCode, {N | ∃ h : ∃ M, FitsCodes c.1 c.2 M, N = h.choose}

theorem countable_listedNests : listedNests.Countable := by
  refine countable_iUnion fun c => Set.Subsingleton.countable ?_
  rintro N ⟨h, rfl⟩ M ⟨h', rfl⟩
  rfl

theorem valid_of_listed {N : Nest} (hN : N ∈ listedNests) : N.valid := by
  obtain ⟨c, h, rfl⟩ := mem_iUnion.1 hN
  exact h.choose_spec.1

/-- Every witness nest is replaced by a listed one for the same compact arm
and the same allowed open set. -/
theorem exists_listed {N : Nest} (hN : N.valid) {K O : Set ℂ} (hK : IsCompact K)
    (hKN : K ⊆ capRel N.inner) (hO : IsOpen O)
    (hNO : closure (points N.outer.inside) ⊆ O) :
    ∃ M ∈ listedNests, K ⊆ capRel M.inner ∧
      closure (points M.outer.inside) ⊆ O ∩ upperClosed := by
  obtain ⟨b, hKb, hbN⟩ := exists_ballUnion hK hKN fun z hz => capRel_relOpen hN.1 hz
  have hcpt := isCompact_closure_points hN.2.2.1
  have hup : closure (points N.outer.inside) ⊆ upperClosed :=
    closure_minimal (fun z hz => show (0 : ℝ) ≤ z.im from le_of_lt (points_subset_H hN.2.2.1 hz))
      isClosed_upperClosed
  obtain ⟨d, hNd, hdO⟩ := exists_ballUnion (S := O ∩ upperClosed) hcpt
    (subset_inter hNO hup) fun z hz => by
      obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hO z hz.1
      exact ⟨ε, hε, fun w hw => ⟨h hw.1, hw.2⟩⟩
  have h : ∃ M, FitsCodes b d M := ⟨N, hN, hbN, hNd⟩
  have hM := h.choose_spec
  refine ⟨h.choose, mem_iUnion.2 ⟨(b, d), h, rfl⟩, ?_, ?_⟩
  · exact fun z hz => hM.2.1 (subset_closure ⟨hKb hz, capRel_subset_upperClosed hN.1 (hKN hz)⟩)
  · intro z hz
    refine hdO (subset_closure ⟨hM.2.2 hz, ?_⟩)
    exact closure_minimal
      (fun w hw => show (0 : ℝ) ≤ w.im from le_of_lt (points_subset_H hM.1.2.2.1 hw))
      isClosed_upperClosed hz

end IGBlueprint.Lib.N27_3

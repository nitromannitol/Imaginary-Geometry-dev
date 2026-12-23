import IGBlueprint.Lib.N79_1FedPsdPts
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N79_1FedConFld

/-!
# `PathSide` of node 79.1: the path in one door

`code_inj`: a closed set which is not empty is known from its code. `not_bad`: if, for each door of a list, the path and the line `L` are lines of the field in
the door, then the path does not leave `L` at the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPsd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.AnnularCut (halfDisc)
open IGBlueprint.Lib.N79_1RulBas (lowAngle)
open IGBlueprint.Lib.N79_1FedCon (disc_le mem_disc)
open IGBlueprint.Lib.N79_1Edge (rot continuous_rot injective_rot)
open IGBlueprint.Lib.N24_2Fin (pc pd)

/-! ### The code of a wall -/

theorem code_inj {K K' : Set ℂ} (hK : IsClosed K) (hK' : IsClosed K') (h0 : K.Nonempty) (h0' : K'.Nonempty) (h : code K = code K') : K = K' := by
  have h1 : (fun z => infDist z K) = fun z => infDist z K' :=
    (TopologicalSpace.denseRange_denseSeq ℂ).equalizer (continuous_infDist_pt K) (continuous_infDist_pt K') h
  ext z
  rw [hK.mem_iff_infDist_zero h0, hK'.mem_iff_infDist_zero h0', show infDist z K = infDist z K' from congrFun h1 z]

theorem wall_closed (M : Curve) (o ρ : ℝ) : IsClosed (wallOf M o ρ) :=
  isClosed_closedBall.inter ((N9_8.isClosed_trace M).preimage OnePoint.continuous_coe)

theorem Door.On.nonempty {d : Door} {K : Set ℂ} {o ρ : ℝ} (h : d.On K o ρ) : K.Nonempty :=
  ⟨_, h.wall (-d.c) (by have : (0:ℝ) < d.ε := by exact_mod_cast h.pos
                        simpa using this)⟩

/-- The list `D` is enough for the wall `K`. -/
def Enough (K : Set ℂ) (o ρ : ℝ) (D : ℕ → Door) : Prop := ∀ d : Door, d.On K o ρ → ∀ x : ℝ, |x + d.c| < d.ε →
  ∃ n, (D n).On K o ρ ∧ (D n).Θ '' (D n).low ⊆ d.Θ '' d.low ∧ ∃ x' : ℝ, |x' + (D n).c| < (D n).ε ∧ (D n).Θ x' = d.Θ x ∧
    (D n).Θ '' (D n).core ∈ 𝓝[d.Θ '' d.core] (d.Θ x)

/-- **The choice of the doors by the code of the wall.** -/
theorem exists_list (h : DoorList) (o ρ : ℝ) : ∃ D : (ℕ → ℝ) → ℕ → Door, ∀ K : Set ℂ, IsClosed K → K.Nonempty → Linked K o ρ → Enough K o ρ (D (code K)) := by
  have h1 : ∀ κ : ℕ → ℝ, ∃ D : ℕ → Door, ∀ K : Set ℂ, IsClosed K → K.Nonempty → Linked K o ρ → code K = κ → Enough K o ρ D := fun κ => by
    by_cases hκ : ∃ K : Set ℂ, IsClosed K ∧ K.Nonempty ∧ Linked K o ρ ∧ code K = κ
    · obtain ⟨K, hK, h0, hl, rfl⟩ := hκ
      obtain ⟨D, hD⟩ := h K o ρ hK hl
      exact ⟨D, fun K' hK' h0' _ e => (code_inj hK' hK h0' h0 e).symm ▸ hD⟩
    · exact ⟨fun _ => ⟨0, 0, id, 0⟩, fun K hK h0 hl e => absurd ⟨K, hK, h0, hl, e⟩ hκ⟩
  choose D hD using h1
  exact ⟨D, fun K hK h0 hl => hD _ K hK h0 hl rfl⟩

/-! ### The door of the list -/

theorem emb_id : IsEmbedding fun z : ℂ => id (pt z) := OnePoint.isOpenEmbedding_coe.isEmbedding
theorem emb_rot : IsEmbedding fun z : ℂ => rot (pt z) :=
  (continuous_rot.isClosedEmbedding injective_rot).isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding

/-- Near the time `t` the points of the curve are near its point at `t`. -/
theorem near_of {F : ℂ → Sph} (hF : IsEmbedding F) {C : Curve} {t : ℝ} {z₀ : ℂ} (h : C.run t = F z₀) {W : Set ℂ} (hW : W ∈ 𝓝 z₀) :
    ∀ᶠ u in 𝓝 t, ∀ z, C.run u = F z → z ∈ W := by
  rw [hF.nhds_eq_comap] at hW
  obtain ⟨W', h1, h2⟩ := hW
  have h3 : ContinuousAt C.run t := (N17_2Window.continuous_run C).continuousAt
  filter_upwards [h3.eventually_mem (show W' ∈ 𝓝 (C.run t) by rw [h]; exact h1)] with u hu z hz
  exact h2 (show F z ∈ W' from hz ▸ hu)

theorem Door.At.small {d d' : Door} {f : Sph → Sph} (hF : IsEmbedding fun z : ℂ => f (pt z)) {C : Curve} {t x x' : ℝ}
    (h1 : C.run t = f (pt (d.Θ x))) (h2 : ∀ᶠ u in 𝓝 t, C.run u ∈ (fun ζ => f (pt (d.Θ ζ))) '' d.core) (hx : |x' + d'.c| < d'.ε)
    (e : d'.Θ x' = d.Θ x) (hn : d'.Θ '' d'.core ∈ 𝓝[d.Θ '' d.core] (d.Θ x)) : d'.At f C t := by
  refine ⟨⟨x', hx, by rw [e]; exact h1⟩, ?_⟩
  obtain ⟨W, hW, hW'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hn
  filter_upwards [h2, near_of hF h1 hW] with u ⟨ζ, hζ, e1⟩ h3
  obtain ⟨ζ', h4, e2⟩ := hW' ⟨h3 (d.Θ ζ) e1.symm, ζ, hζ, rfl⟩
  exact ⟨ζ', h4, by show f (pt (d'.Θ ζ')) = _; rw [e2]; exact e1⟩

theorem Free.small {I : AnnularCut} {x : ℝ} {r : Radial} {s : ℝ≥0} {d d' : Door} {K : Set ℂ} {o ρ : ℝ} (h : Free I x r s d) (hd : d.On K o ρ)
    (hd' : d'.On K o ρ) (hs : d'.Θ '' d'.low ⊆ d.Θ '' d.low) : Free I x r s d' := by
  intro ζ hζ h0 j
  obtain ⟨ζ', h1, e⟩ := hs ⟨ζ, hζ, rfl⟩
  rw [← e]
  refine h ζ' h1 (lt_of_le_of_ne h1.1 fun h2 => (hd'.room ζ hζ h0).1 ?_) j
  have h3 : ζ' = (ζ'.re : ℂ) := Complex.ext (by simp) (by simp [← h2])
  rw [← e, h3]
  refine hd.wall _ ?_
  have := h1.2
  rwa [h3, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at this

/-- **A door reads only the field in the half disc of the edge.** -/
theorem read_restrict {d : Door} {K : Set ℂ} {o ρ : ℝ} {c ε : ℚ} (hd : d.On K o ρ) (hb : |o + c| + ρ < ε) (χ : ℝ) (h : HField) :
    d.read χ (restrictField (halfDisc c ε) h) = d.read χ h := by
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  have hle : points (halfDisc d.c d.ε) ⊆ points (halfDisc d.c (2 * (d.ε : ℝ))) := fun ζ hζ => by
    rw [mem_disc] at hζ ⊢; exact ⟨hζ.1, by linarith [hζ.2]⟩
  refine N27_1.pullAdd_restrict_input (disc_le c ε) (hd.diff.mono hle) (hd.inj.mono fun ζ hζ => ?_) (fun ζ hζ => ?_)
    (continuousOn_const.mul (hd.lift.1.mono hle)) h
  · have := mem_disc.1 (hle hζ); exact ⟨this.1.le, this.2⟩
  · have h1 := mem_disc.1 (hle hζ)
    obtain ⟨-, h2, h3⟩ := hd.room ζ ⟨h1.1.le, h1.2⟩ h1.1
    refine mem_disc.2 ⟨h2, ?_⟩
    have h4 : d.Θ ζ + (c : ℝ) = (d.Θ ζ - o) + ((o + c : ℝ) : ℂ) := by push_cast; ring
    rw [h4]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith

/-! ### The path does not leave the line -/

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {c ε : ℚ}

theorem not_bad {i : Idx} (hi : i.Ok p I c ε) {D : (ℕ → ℝ) → ℕ → Door} (hD : ∀ K : Set ℂ, IsClosed K → K.Nonempty → Linked K i.o i.ρ → Enough K i.o i.ρ (D (code K)))
    
    {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} {ω : Cod × HField} (hs : restrictField (halfDisc c ε) ω.2 = readHalf p I c ε (pd ω.1).2) {κ : ℕ → ℝ}
    (hl : Linked (wallOf (i.wal p I c ε ω.2) i.o i.ρ) i.o i.ρ) (hκ : code (wallOf (i.wal p I c ε ω.2) i.o i.ρ) = κ) (h1 : ∀ n, PathGood p I x V c ε i.s i.k i.o i.ρ (D κ n) ω.1)
    (h2 : ∀ n, RawGood p.q V (I.edgeSteps p c ε) (-(i.y : ℝ)) 0 (lowAngle p false i.m) i.o i.ρ (D κ n) ω.2) : ω ∉ Bad p I x c ε i := by
  rintro ⟨A, d, t, τ, M, hn⟩
  refine hn ?_
  set C := i.lin p I c ε ω.2 with hC
  set K := wallOf (i.wal p I c ε ω.2) i.o i.ρ with hK
  obtain ⟨⟨x₁, hx₁, e₁⟩, ev₁⟩ := M.at_path
  obtain ⟨⟨x₂, hx₂, e₂⟩, ev₂⟩ := M.at_line
  have e₃ : d.Θ x₂ = d.Θ x₁ := by
    have h3 := M.same
    rw [e₁, e₂] at h3
    exact (emb_rot.injective h3).symm
  obtain ⟨n, hon, hsub, x', hx', e₄, hnb⟩ := hD K (wall_closed _ _ _) M.on.nonempty hl d M.on x₁ hx₁
  rw [hκ] at hon hsub hx' e₄ hnb
  set d' := D κ n with hd'
  have a1 : d'.At rot A t := Door.At.small emb_rot e₁ ev₁ hx' e₄ hnb
  have a2 : d'.At id C τ := Door.At.small emb_id e₂ ev₂ hx' (e₄.trans e₃.symm) (e₃ ▸ hnb)
  obtain ⟨y, hy, O, hO, hOy⟩ := h2 n hon τ M.time' a2
  have hg : d'.read (chi p.q) (readHalf p I c ε (pd ω.1).2) = d'.read (chi p.q) ω.2 := by rw [← hs]; exact read_restrict hon hi.ball _ _
  have hp := (h1 n (M.wall ▸ hon) (M.free.small M.on hon hsub) A M.line t M.time M.new a1) y
  rw [hg] at hp
  have hp := hp hy
  -- near the time `t` the path is near the contact
  have e₅ : A.run t = rot (pt (d.Θ x₂)) := by rw [e₃]; exact e₁
  have hW : (pt ⁻¹' O : Set ℂ) ∈ 𝓝 (d.Θ x₂) := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (by
    have e₆ : C.run τ = pt (d.Θ x₂) := e₂
    have h7 : O ∈ 𝓝 (C.run τ) := hO
    rw [e₆] at h7; exact h7)
  have hnear : ∀ᶠ u in 𝓝 t, ∀ w, A.run u = rot w → w ∈ O := by
    filter_upwards [near_of emb_rot e₅ hW, ev₁] with u h3 h6 w hw
    obtain ⟨ζ, -, h4⟩ := h6
    have h5 : w = pt (d.Θ ζ) := injective_rot (hw.symm.trans h4.symm)
    rw [h5]; exact h3 _ h4.symm
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
  have hnear : ∀ u, |u - t| < δ → ∀ w, A.run u = rot w → w ∈ O := fun u hu => hnear (by rwa [Real.dist_eq])
  obtain ⟨u, hu0, hut, hu⟩ := M.before
  obtain ⟨w, hw, hw1, hw'⟩ := hp ⟨max u (t - δ/2), hu0.trans (le_max_left _ _), max_lt hut (by linarith), fun v hv => by
    obtain ⟨z, hz, e⟩ := hu v ⟨(le_max_left _ _).trans hv.1, hv.2⟩
    have h3 := (le_max_right u (t - δ/2)).trans hv.1
    exact ⟨z, (hOy z (hnear v (by rw [abs_lt]; constructor <;> linarith [hv.2]) z e.symm)).1 hz, e⟩⟩
  refine ⟨min w (t + δ/2), lt_min hw (by linarith), (min_le_left _ _).trans_lt hw1, fun v hv => ?_⟩
  obtain ⟨z, hz, e⟩ := hw' v ⟨hv.1, hv.2.trans (min_le_left _ _)⟩
  have h3 := hv.2.trans (min_le_right w (t + δ/2))
  exact ⟨z, (hOy z (hnear v (by rw [abs_lt]; constructor <;> linarith [hv.1]) z e.symm)).2 hz, e⟩

end IGBlueprint.Lib.N79_1FedPsd

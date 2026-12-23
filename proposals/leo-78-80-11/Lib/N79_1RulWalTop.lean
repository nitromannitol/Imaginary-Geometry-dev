import IGBlueprint.Lib.N79_1RulWalOne
import IGBlueprint.Lib.N79_1RulWalFr2
import IGBlueprint.Lib.N79_1RulGroRng
import IGBlueprint.Lib.N79_1RulHldPts

/-!
# `WallStep` (step 1b of 79.1): the assembly

`wall_of_tame`: the walls of each disk, if the held line does not cross its next copy and misses the forbidden part of the inner edge.
`wallStep_of`: `WallStep` from `CopyStep` and `SkipStep`. `wallStep_of_parts`: from the four parts of `holdStep_of_parts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulWal

open IGBlueprint N29_1 N29_2 N29_5Fin N79_1RulHld
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (rail baseRange Fits WallStep IsFirst InAll held onHeld)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}
variable {l l' : ℝ → ℂ} {φ φ' : ℝ → ℝ} {e e' s₀ s₀' h₀ Y Y' : ℝ}

/-- The disk is embedded in the annulus. -/
theorem way_inj (hI : I.marked) (hD : D ∈ I.disks A second) (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y')
    (P : Plane I D (localCoord D.chart) l l') :
    InjOn (fun z => localCoord (I.logPoint ∘ value) (localCoord D.chart z)) H := by
  intro z hz w hw h
  have h1 : N79_1Rul.Gro.zeta I D z = N79_1Rul.Gro.zeta I D w := (N79_1Rul.Gro.ring_map hI).2.injOn
    (N79_1Rul.Gro.zeta_maps hD hz) (N79_1Rul.Gro.zeta_maps hD hw) h
  obtain ⟨n, hn⟩ := exp_eq_deck h1
  have h2 : localCoord D.chart z = deck n (localCoord D.chart w) := by
    have : localCoord D.chart z = (localCoord D.chart z - (I.modulus : ℂ)) + I.modulus := by ring
    rw [this, hn]; simp only [deck]; ring
  have h3 := X.sep _ (P.gap w hw) n (h2 ▸ P.gap z hz)
  rw [h3] at h2
  refine P.inj (subset_closure hz) (subset_closure hw) (h2.trans ?_)
  simp [deck]

theorem lt_one {s : ℝ} (hs : s ≤ 1) {M y : ℝ} (hM : 0 < M) (h0 : (l s).re = 0)
    (hr : ∀ t, 1 ≤ t → l t = ((M + (t - 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I) : s < 1 := by
  refine lt_of_le_of_ne hs fun h => ?_
  rw [h, hr 1 le_rfl] at h0; simp at h0; exact hM.ne' h0

/-- **The two sides of a disk.** -/
theorem halves (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') (hD : D ∈ I.disks A second) :
    ∃ (T : ℂ → ℂ → ℝ), Plane I D (localCoord D.chart) l l' ∧ PairLift (closure H) (localCoord D.chart) T ∧
      ∀ s : Side, ∃ (m G : ℝ → ℂ) (ψ ρ : ℝ → ℝ) (c r₀ T₁ y h a a' : ℝ),
        Half2 I A second D (localCoord D.chart) T s m G ψ ρ c r₀ h₀ T₁ y h a a' := by
  obtain ⟨Fh, Kh, T₁, T₁', h, h', a, a', b, b', P, a0, b0, hen, hab, G⟩ := chart_good X hD
  obtain ⟨T, τ, σ, hT, L, L'⟩ := G.W.flanks P.diff G.dis
  have Q := X.P.X
  have Dt := duet_of X.P
  obtain ⟨caT, cbT⟩ := Dt.contact hab
  have B1 := lt_one Q.s1 Q.wide Q.D.re0 Q.right
  have B2 := lt_one Q.s1' Q.wide Q.D'.re0 Q.right'
  have one : ∀ t ≤ 1, Fh t = dev l s₀ h₀ t ∧ Kh t = dev l' s₀' h₀ t := fun t ht =>
    ⟨G.X.early t (by linarith), G.X'.early t (by linarith)⟩
  have ends : second = false → (a = 0 ∧ 1 < a' ∨ 1 < a) ∧ (b = 0 ∧ 1 < b' ∨ 1 < b) := fun hs => by
    subst hs
    rcases X.contact a0 b0 hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have p1 : 0 < a' := ha ▸ G.W.haa
      have p2 : 0 < b' := hb ▸ G.W.hbb
      have top := G.W.top
      have key : 1 < a' ∧ 1 < b' := by
        have both : a' < 2 - s₀ → b' < 2 - s₀' → 1 < a' ∧ 1 < b' := fun q1 q2 => by
          rw [G.X.early _ q1.le, G.X'.early _ q2.le] at top
          rcases X.contact p1.le p2.le top with h | h
          · exact absurd h.1 p1.ne'
          · exact h
        rcases lt_or_ge a' (2 - s₀) with q1 | q1 <;> rcases lt_or_ge b' (2 - s₀') with q2 | q2
        · exact both q1 q2
        · have h1 := G.X'.re_ge q2
          have h2 := Dt.sF.re _ q1
          rw [← G.X.early _ q1.le, top] at h2
          linarith
        · have h1 := G.X.re_ge q1
          have h2 := Dt.sK.re _ q2
          rw [← G.X'.early _ q2.le, ← top] at h2
          linarith
        · exact ⟨by linarith, by linarith⟩
      exact ⟨Or.inl ⟨ha, key.1⟩, Or.inl ⟨hb, key.2⟩⟩
    · exact ⟨Or.inr ha, Or.inr hb⟩
  refine ⟨T, P, hT, fun s => ?_⟩
  cases s
  · exact ⟨l', Kh, φ', σ, e', s₀', T₁', Y', h', b, b', ⟨⟨Q.D', X.joint', Dt.sK, G.X', X.rep', B2, Q.re'⟩, L', b0, G.hb, Q.lt', G.high,
      fun y hy => X.base' hy, by rw [hen, hab, G.X'.early b cbT.le], X.height, fun hs => (X.near hs).2, fun hs => (ends hs).2⟩⟩
  · exact ⟨l, Fh, φ, τ, e, s₀, T₁, Y, h, a, a', ⟨⟨Q.D, X.joint, Dt.sF, G.X, X.rep, B1, Q.re⟩, L, a0, G.ha, Q.lt, G.low,
      fun y hy => X.base hy, by rw [hen, G.X.early a caT.le], X.height, fun hs => (X.near hs).1, fun hs => (ends hs).1⟩⟩

/-- **The walls of one disk.** -/
theorem wall_one (hI : I.marked) (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') (hD : D ∈ I.disks A second) {a : ℂ → ℝ}
    (ha : Lift H (localCoord D.chart) a) : ∃ (k : ℤ) (T : ℂ → ℂ → ℝ), Fits I A second D T (fun z => a z + fullTurn * k) ∧
      N79_1Rul.Walls I A second D (fun z => a z + fullTurn * k) := by
  obtain ⟨T, P, hT, S⟩ := halves X hD
  have hm : D.marked := hD.2.1
  have hTH : PairLift H (localCoord D.chart) T :=
    ⟨hT.1.mono fun x hx => ⟨subset_closure hx.1, subset_closure hx.2.1, hx.2.2⟩,
      fun z hz w hw => hT.2 z (subset_closure hz) w (subset_closure hw)⟩
  obtain ⟨α, hα, hαT⟩ := diag_lift P.diff (P.inj.mono subset_closure) hTH
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const hHc ⟨Complex.I, show 0 < Complex.I.im by simp⟩ hα.1 ha.1 hα.2 ha.2
  have hlim : ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (a z + fullTurn * k)) := fun z hz => by
    rw [← hk z hz]; exact hαT z hz
  have val : ∀ x : ℝ, D.chart (realPt x) = pt (localCoord D.chart (x : ℂ)) := fun x => P.val _ (real_cl x)
  choose m G ψ ρ c r₀ T₁ y h b b' S using S
  refine ⟨k, T, ⟨hT, hlim, ?_⟩, way_inj hI hD X P, P.far, ?_, ?_, ?_, ?_⟩
  · intro s x hx z hz hxz u hu v hv h1 h2
    exact rail_fits (S s).B (S s).L (S s).a0 hx hz hxz hu.2 hv.2 (pt_emb.injective ((val x).symm.trans h1))
      (pt_emb.injective ((val z).symm.trans h2))
  · -- the entrance is off the edge
    have hc := N79_1Rul.chart_zero hm
    rw [← hc, show D.chart (pt 0) = pt (localCoord D.chart 0) from P.val 0 (mem_cl.2 le_rfl)]
    rintro ⟨w, hw, h1⟩
    have h2 := pt_emb.injective h1
    subst h2
    obtain ⟨Fh, Kh, _, _, _, _, a₁, _, b₁, _, _, _, _, hen, hab, Gd⟩ := chart_good X hD
    have h3 := (duet_of X.P).sF.re a₁ ((duet_of X.P).contact hab).1
    rw [← Gd.W.zF.trans (Gd.X.early a₁ ((duet_of X.P).contact hab).1.le)] at h3
    exact h3.ne hw
  · intro hF s
    obtain ⟨x, -, -, h1⟩ := (S s).nearest P hm hF
    rw [h1]; exact abs_nonneg x
  · intro s x hx h1
    exact (S s).dense P hT hlim hx h1
  · have hfin : (⋃ s : Side, ({x ∈ s.ray | ρ s |x| = 1} ∪ {x ∈ s.ray | ρ s |x| = 2 - r₀ s})).Finite := by
      have : Finite Side := Finite.of_injective (fun s : Side => decide (s = .left)) fun s t => by cases s <;> cases t <;> simp
      exact Set.finite_iUnion fun s => ((S s).finite 1).union ((S s).finite _)
    refine ⟨hfin.toFinset, fun s x hx hxE => (S s).places P hT hlim hm hx (fun h1 => hxE ?_) fun h1 => hxE ?_⟩
    · exact hfin.mem_toFinset.2 (mem_iUnion.2 ⟨s, Or.inl ⟨hx, h1⟩⟩)
    · exact hfin.mem_toFinset.2 (mem_iUnion.2 ⟨s, Or.inr ⟨hx, h1⟩⟩)

/-- **`WallStep` for one held line.** -/
theorem wall_of_tame (hI : I.marked) (hs : I.separated) (h1 : A.Simple) (h2 : A.start = I.start (!second))
    (h3 : A.finish ∈ I.oneEdge) (h4 : A.firstTime I.oneEdge = 1) (h5 : A.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge) (h : Tame I A second) :
    ∀ D ∈ I.disks A second, ∀ a : ℂ → ℝ, Lift H (localCoord D.chart) a →
      ∃ (k : ℤ) (T : ℂ → ℂ → ℝ), Fits I A second D T (fun z => a z + fullTurn * k) ∧
        N79_1Rul.Walls I A second D (fun z => a z + fullTurn * k) := by
  have P := arm_of hI.2.2.2.1 h1 h2 h3 h4 h5
  intro D hD a ha
  cases second
  · obtain ⟨φ, φ', s₀, s₀', X⟩ := set_second hs P h
    exact wall_one hI X hD ha
  · obtain ⟨φ, φ', X⟩ := set_first hs P h
    exact wall_one hI X hD ha

/-- **`WallStep`** from the order of a held line and its copy and the places on the inner edge. -/
theorem wallStep_of (hC : CopyStep) (hS : SkipStep) : WallStep := by
  intro p hp hL I hI hs hm second
  filter_upwards [held_graph hI (hL I hI hs) (N79_1Rul.receiveStep I hI _), hC p hp hL I hI hs hm second, hS p hp hL I hI hs hm second]
    with h h1 h2 h3
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h1
  exact wall_of_tame hI hs a1 a2 a3 a4 a5 ⟨h2, h3⟩

/-- **`WallStep`** from the four open parts. -/
theorem wallStep_of_parts (hMeet : CopyMeetStep) (hBase : CopyBaseStep) (hMark : N79_1RulOrd.MarkStep) (hSec : SkipSecondStep) : WallStep :=
  wallStep_of (copyStep_of hMeet hBase hMark) (skipStep_of hMark hSec)

end IGBlueprint.Lib.N79_1RulWal

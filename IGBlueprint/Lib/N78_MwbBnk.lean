import IGBlueprint.Lib.N78_MwbCor

/-!
# Node 78.1, `ChordStep`: the chord of the last chamber ends at no bank

`bank_end`: the two banks meet the outer edge only in their two ends. `corner_miss`: the chord of a terminal word of the last chamber with the exit
`X.finish` misses these ends almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mwb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1RulWal IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.Lib.N79_1Rul (rail)

attribute [-instance] IGBlueprint.curveTopology

variable {p : PairParameters} {I : AnnularCut} {A X : Curve} {s : Bool} {D : Chamber}

/-- The banks meet the outer edge in the ends of the two walls only. -/
theorem bank_end {l l' : ℝ → ℂ} {φ φ' : ℝ → ℝ} {e e' s₀ s₀' H Y Y' : ℝ} (Z : Set2 I A s l l' φ φ' e e' s₀ s₀' H Y Y') {z : Sph}
    (hz : z ∈ I.oneEdge) (hb : z ∈ (I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) : ∃ σ : Side, z = pt (rail I A s σ 1) := by
  obtain ⟨ζ, hζ, rfl⟩ := hz
  have hζ : ζ.re = I.modulus := hζ
  have Q := Z.P.X
  have Dt := duet_of Z.P
  have B1 := lt_one Q.s1 Q.wide Q.D.re0 Q.right
  have B2 := lt_one Q.s1' Q.wide Q.D'.re0 Q.right'
  rcases hb with hb | hb
  · obtain ⟨⟨t, rfl⟩, -⟩ := (Z.P.B.mem ζ).1 hb
    refine ⟨.right, ?_⟩
    rw [Dt.sF.edge hζ, dev_right Q.D.re0 (by linarith), Z.rep.eq 1, Z.rep.one]; congr 2; ring
  · obtain ⟨⟨t, rfl⟩, -⟩ := (Z.P.C.mem ζ).1 hb
    refine ⟨.left, ?_⟩
    rw [Dt.sK.edge hζ, dev_right Q.D'.re0 (by linarith), Z.rep'.eq 1, Z.rep'.one]; congr 2; ring

theorem value_edge {z : Sph} (hz : z ∈ I.oneEdge) : z = pt ((I.modulus : ℂ) + ((value z).im : ℝ) * Complex.I) ∧
    value z = (I.modulus : ℂ) + ((value z).im : ℝ) * Complex.I := by
  obtain ⟨ζ, hζ, rfl⟩ := hz
  have hζ : ζ.re = I.modulus := hζ
  have h : ζ = (I.modulus : ℂ) + (ζ.im : ℝ) * Complex.I := by rw [← hζ]; exact (Complex.re_add_im ζ).symm
  exact ⟨congrArg pt h, h⟩

/-- **The corners are missed.** -/
theorem corner_miss (hp : p.good) (hI : I.marked) (hm : I.outer.matched p) (cr : I.crossing (if s then (A, X) else (X, A))) (hD : D ∈ I.disks A s)
    (hen : D.enter ∉ I.oneEdge) (hL : D.leave = X.finish) {w : Word} (hw : I.terminalWord p s A D w) :
    ∀ᵐ c ∂chordal p.q w, ∀ q ∈ closure half, D.chart q ∈ I.oneEdge → D.chart q ∈ (I.pieces A s).1.trace ∪ (I.pieces A s).2.trace → q ∉ c.trace := by
  have hdm : D.marked := hD.2.1
  obtain ⟨l, l', φ, φ', e, e', s₀, s₀', H, Y, Y', Z⟩ := N78_Mhg.exists_set hI cr.1
  obtain ⟨T, P, -, S⟩ := halves Z hD
  have hA : A.finish ∈ I.receive (!s) := by cases s <;> [exact cr.2.2; exact cr.2.1]
  have hX : X.finish ∈ I.receive s := by cases s <;> [exact cr.2.1; exact cr.2.2]
  obtain ⟨a1, a2⟩ := value_edge hA.1
  obtain ⟨x1, -⟩ := value_edge hX.1
  set yA := (value A.finish).im
  set yL := (value X.finish).im
  have win := IGBlueprint.Root782.receive_window I p hI hm s (a1 ▸ hA) (x1 ▸ hX)
  have hL' := hL.trans x1
  have hrail : ∀ σ : Side, rail I A s σ 1 = (I.modulus : ℂ) + ((yA + fullTurn * bankTurn s σ : ℝ) : ℂ) * Complex.I := fun σ => by
    rw [rail_end, a2]; simp only [deck]; push_cast; ring
  have h2π : fullTurn = 2 * π := rfl
  have hk : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  -- one side
  have one : ∀ σ : Side, ∀ᵐ c ∂chordal p.q w, ∀ x ∈ σ.ray, D.chart (realPt x) = pt (rail I A s σ 1) → realPt x ∉ c.trace := fun σ => by
    by_cases hx : ∃ x ∈ σ.ray, D.chart (realPt x) = pt (rail I A s σ 1)
    · obtain ⟨x, hx, hxz⟩ := hx
      obtain ⟨m, G, ψ, ρ, c, r₀, T₁, y, h, a, a', S⟩ := S σ
      obtain ⟨h1, h2⟩ := corner_alive hp hI hm (a1 ▸ hA) a2 S P hdm hen hL' hw hx (by rw [hxz, corner_rail S])
      filter_upwards [polar_alive hk hw.1.1 σ (ray_abs hx).2 h1 h2] with c hc x' hx' hxz'
      rw [(ray_abs hx).1] at hc
      rwa [N79_1Rul.chart_inj hdm (N9_8.realPt_mem_closure_half x') (N9_8.realPt_mem_closure_half x) (hxz'.trans hxz.symm)]
    · exact Eventually.of_forall fun c x hx' h => absurd ⟨x, hx', h⟩ hx
  filter_upwards [one .left, one .right] with c c1 c2 q hq hq1 hq2 hqc
  obtain ⟨σ, hσ⟩ := bank_end Z hq1 hq2
  rw [hrail] at hσ
  -- the place is real
  have hq0 : q ≠ pt 0 := fun h => hen (by rw [← N79_1Rul.chart_zero hdm, ← h]; exact hq1)
  have hqp : q ≠ pole := fun h => by
    rw [h, (N79_1Rul.chart_strip hdm).1.2.2, hL'] at hσ
    have h1 := (line_eq.1 hσ).2
    simp at h1
    cases s <;> cases σ <;> simp [bankTurn, Side.select] at h1 win <;> linarith [win.1, win.2]
  obtain ⟨z, rfl⟩ := exists_pt hqp
  have hzim : z.im = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (mem_cl.1 (N79_1RulHld.closure_pt.1 hq))
    have h1 := N79_1RulMov.disk_sub hD ((N79_1Rul.chart_strip hdm).1.1.1.2.2.1.1 ⟨z, h, rfl⟩ : D.chart (pt z) ∈ D.U)
    obtain ⟨u, hu, hu'⟩ := h1
    rw [hσ] at hu'
    exact hu.2.ne (line_eq.1 hu').1
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simpa using hzim)⟩
  have hx0 : x ≠ 0 := fun h => hq0 (by rw [h]; simp)
  -- it lies on the side of its corner
  rcases lt_or_gt_of_ne hx0 with h | h
  · have hx : x ∈ Side.left.ray := show 0 < Side.left.sign * x by simp only [Side.sign]; linarith
    obtain ⟨m, G, ψ, ρ, c, r₀, T₁, y, h, a, a', S⟩ := S .left
    have h1 : yL < _ ∧ _ ≤ y := (corner_side S P hdm hL' hx hσ).1
    cases σ
    · exact c1 x hx (hσ.trans (congrArg pt (hrail _).symm)) hqc
    · exfalso
      cases s <;> simp [bankTurn, Side.select] at h1 win <;> linarith [win.1, win.2, h1.1]
  · have hx : x ∈ Side.right.ray := show 0 < Side.right.sign * x by simp only [Side.sign]; linarith
    obtain ⟨m, G, ψ, ρ, c, r₀, T₁, y, h, a, a', S⟩ := S .right
    have h1 : y ≤ _ ∧ _ < yL := (corner_side S P hdm hL' hx hσ).1
    cases σ
    · exfalso
      cases s <;> simp [bankTurn, Side.select] at h1 win <;> linarith [win.1, win.2, h1.2]
    · exact c2 x hx (hσ.trans (congrArg pt (hrail _).symm)) hqc

end IGBlueprint.Lib.N78_Mwb

import IGBlueprint.Lib.N79_1DmaEdg
import IGBlueprint.Lib.N79_1ConArcTouch

/-!
# Node 79.1: `ContactNext` and `ArcTouch`

`contactNext`: the statement of the other group, in their words: the contact is a landing of the stage behind an edge line (`edge_again`), and the later contacts are further from
the start (`further`), hence from the force mark. `arcTouch` from it by their `arcTouch_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Dma

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N79_1Dlm (EdgeStage eW toStrip toStrip_inj toStrip_real edge_stage)
open IGBlueprint.Lib.N79_1RulOrd (Graph Tail start_value)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Dkx (prefix_run ext_run lines_level AtLevel)

variable {p : PairParameters} {I : AnnularCut}

/-- The side of a contact of the first line. -/
theorem side_of (hs : I.separated) {A : Curve} {s y : ℝ} (hy : A.run s = pt ((y : ℂ) * Complex.I))
    (harc : ∃ y₁, IGBlueprint.Line2Contacts.TurnArc I y₁ ∧ A.run s = pt ((y₁ : ℂ) * Complex.I)) :
    I.driver < y ∧ I.force < y ∨ y < I.driver ∧ y < I.force := by
  obtain ⟨y₁, h1, e1⟩ := harc
  have e2 : y₁ = y := by
    have := congrArg Complex.im (OnePoint.coe_injective (e1.symm.trans hy))
    simpa using this
  have h3 := hs.1
  have h4 := hs.2
  rcases IGBlueprint.Root79Line2.turnArc_out hs (e2 ▸ h1) with h2 | h2
  · exact .inl ⟨by linarith, h2⟩
  · exact .inr ⟨by linarith, by linarith⟩

/-- The line runs along one edge line at the contact. -/
theorem edge_at {h : Fld I.window} {A : Curve} (hA : I.follows p h false A) {s : ℝ} (hsI : s ∈ Ioo (0:ℝ) 1) (hbase : A.run s ∈ I.base) :
    ∃ (c ε x : ℚ) (a b : ℝ), I.refOk p false (.inr (c, ε, (x : ℝ))) ∧ 0 < a ∧ a < s ∧ s < b ∧ b < 1 ∧
      (A.part a b).subarc (I.edgeLine p false c ε x h) := by
  obtain ⟨c, ε, y₀, a, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hA.2 s ⟨hsI.1.le, hsI.2⟩ hbase
  rcases h4 with ⟨h4, -⟩ | ⟨ha, has, x, hx⟩
  · exact absurd h4 hsI.1.ne'
  subst hx
  exact ⟨c, ε, x, a, b, ⟨h1, h2, h3, .inr ⟨x, rfl⟩, h5⟩, ha, has, h6, h7, h8⟩

/-- The line is on the edge again at once. -/
theorem first_again {S : Set Sample} (hS : ∀ q ∈ S, ∀ s, q.1.cum s 0 < avoid p.q → Early q.2.1) {h : Fld I.window}
    (hst : ∀ (c ε : ℚ) (y : ℝ), I.refOk p false (.inr (c,ε,y)) → ∃ a g, EdgeStage p I false c ε y S h a g)
    (hn : ∀ (c ε : ℚ) (y : ℝ), I.refOk p false (.inr (c,ε,y)) → (I.edgeLine p false c ε y h).Simple) {A : Curve}
    (hA : A.Simple) (hF : I.follows p h false A) {s y : ℝ} (hsI : s ∈ Ioo (0:ℝ) 1) (hy : A.run s = pt ((y : ℂ) * Complex.I)) (hb : y ∉ bad p I)
    (hoff : ∃ d > (0:ℝ), ∀ t ∈ Ioo (s - d) s, A.run t ∉ I.base) :
    ∀ e > (0:ℝ), ∃ t ∈ Ioo s (s + e), t < 1 ∧ ∃ y' : ℝ, A.run t = pt ((y' : ℂ) * Complex.I) := by
  intro e he
  have hbase : A.run s ∈ I.base := ⟨(y : ℂ) * Complex.I, by simp, hy.symm⟩
  obtain ⟨c, ε, x, a, b, hok, ha, has, h6, h7, h8⟩ := edge_at hF hsI hbase
  obtain ⟨X, g, hX⟩ := hst c ε x hok
  have hm : (x : ℝ) - y ∉ (eW p I false c ε x).marks := fun hm => hb (mem_iUnion.2 ⟨(c, ε, x), hm⟩)
  obtain ⟨t, ht, htb, y', hy'⟩ := edge_again hS hX (hn c ε x hok) hA ha.le has h6 h7.le h8 hy hm hoff e he
  exact ⟨t, ht, htb.trans h7, y', hy'⟩

/-- The later contacts are further from the start. -/
theorem line_further (hI : I.marked) {h : Fld I.window} {n : ℕ} {A B : Curve} (hA : A.Simple) (hB : AtLevel p I h false n B) (hAB : A.Prefix B) {s t y y' : ℝ}
    (hs : 0 < s) (hst : s < t) (ht1 : t < 1) (hy : A.run s = pt ((y : ℂ) * Complex.I)) (hy' : A.run t = pt ((y' : ℂ) * Complex.I)) :
    (I.driver < y → I.driver < y' → y < y') ∧ (y < I.driver → y' < I.driver → y' < y) := by
  have G := hB.graph hI
  rw [start_value] at G
  obtain ⟨α, hα, hr⟩ := prefix_run hA hAB
  exact further (d := I.driver) (by simpa using G) (mul_nonneg hα.1.le hs.le) (mul_lt_mul_of_pos_left hst hα.1)
    ((mul_le_of_le_one_left (hs.trans hst).le hα.2).trans ht1.le)
    ((hr s ⟨hs.le, (hst.trans ht1).le⟩).symm.trans hy) ((hr t ⟨(hs.trans hst).le, ht1.le⟩).symm.trans hy')

/-- **`ContactNext`**, in the words of the other group. -/
theorem contactNext (p : PairParameters) (hp : p.good) : IGBlueprint.ArcNext.ContactNext p := by
  intro I hI hs hmt
  have hk : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  obtain ⟨S, hSc, hS⟩ := exists_early hk
  filter_upwards [edge_stage p I hp hI false hSc, N79_1Dkf.nestInput p I hp hI false, N79_1Dkx.line_countable hp hI false (bad_countable p I),
    lines_level hI (N79_1Dkm.linesGiven hp I hI hs), IGBlueprint.Line2Contacts.lineOneArcT p hp I ⟨hI, hs, hmt⟩] with h hst hn hoffQ hlev harc A hA s hsI y hy hoff e he
  have hbase : A.run s ∈ I.base := ⟨(y : ℂ) * Complex.I, by simp, hy.symm⟩
  have hside := side_of hs hy (harc A hA s hsI hbase).2
  obtain ⟨η, hη, hnear⟩ := near_side (d := I.driver) hy (by rcases hside with h | h; exacts [h.1.ne', h.1.ne])
  obtain ⟨t, ht, ht1, y', hy'⟩ := first_again hS hst (fun c ε y hok => hn.simple (c, ε, y) hok) hA.1 hA.2.2.2.2 hsI hy (fun hb => hoffQ A hA.1 hA.2.2.2.2 s hsI y hb hy) hoff (min e η) (lt_min he hη)
  refine ⟨t, ⟨ht.1, ht.2.trans_le (by gcongr; exact min_le_left _ _)⟩, y', hy', ?_⟩
  have hv := abs_lt.1 (hnear t (by
    rw [abs_of_pos (by linarith [ht.1])]
    have := ht.2.trans_le (add_le_add_right (min_le_right e η) s); linarith) y' hy')
  -- the order along the line
  obtain ⟨N, hN⟩ := hlev false A hA
  obtain ⟨B, hB, hAB⟩ := hN N le_rfl
  obtain ⟨f1, f2⟩ := line_further hI hA.1 hB hAB hsI.1 ht.1 ht1 hy hy'
  rcases hside with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · rw [abs_of_pos (by linarith)] at hv
    exact ⟨fun _ => f1 g1 (by linarith [hv.1]), fun h => absurd h (by linarith)⟩
  · rw [abs_of_neg (by linarith)] at hv
    exact ⟨fun h => absurd h (by linarith), fun _ => f2 g1 (by linarith [hv.2])⟩

/-- **`ArcTouch`.** -/
theorem arcTouch (p : PairParameters) (hp : p.good) : IGBlueprint.Root79Line2.ArcTouch p := IGBlueprint.Root79Line2.arcTouch_of p hp (contactNext p hp)

end IGBlueprint.Lib.N79_1Dma

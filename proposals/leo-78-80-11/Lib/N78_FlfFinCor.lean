import IGBlueprint.Lib.N78_FlfFinRng
import IGBlueprint.Lib.N78_FlfFinFrc
import IGBlueprint.Lib.N78_FlfFinEdg
import IGBlueprint.Lib.N78_CrossPath
import IGBlueprint.Lib.N27_1CurveSplit

/-!
# 78.1, the lift of the first path: the core

`core`: for a marked cut at a single tip of a path with an ordered line, whose piece up to the exit arrives in the receiver, a turn of the cut has a
lift `Lifted` of the path, and this lift keeps off the segment of the inner edge between the two translates of the force around its start.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_FlfFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N78_CrossPath

variable {I : AnnularCut} {A : Curve} {t₁ t₂ : ℝ} {β : ℝ → ℂ}

/-- A lift moved by whole turns is a lift. -/
theorem Way.move (W : Way I A t₁ t₂ β) (j : ℤ) : Way I A t₁ t₂ (fun t => deck j (β t)) where
  lt := W.lt
  lt_one := W.lt_one
  cont := (deck_cont j).comp_continuousOn W.cont
  re := fun t ht => by rw [deck_re]; exact W.re t ht
  start := by rw [deck_re]; exact W.start
  reads := fun t ht => by rw [logPoint_deck]; exact W.reads t ht
  free := fun u hu => by
    simp only [mem_open, deck_re]; exact W.free u hu

/-- A marked cut at a single tip is a `Setup`. -/
theorem exists_setup (hI : I.marked) (hsep : I.separated) {a : Passage} (hc : Cuts a.pos) (hA : a.lifts A) (hg : stubGeometry A) {s : ℝ}
    (hst : singleTip A s) (hs : I.stub = orderedPrefix A s) :
    ∃ σ : ℝ → ℝ, Setup I A a.pos σ ((coordinateRay A).capTime A s) := by
  obtain ⟨⟨σ, h1, h2, h3, h4⟩, h5, h6⟩ := exists_line hc hA hg s
  have hmem := N77_5RayMeas.capTime_mem hg s
  have hrun := N78_TipFacts.run_capTime hg s
  refine ⟨σ, hI, hsep, hc, hmem, h1, h2, h3, h4, h6, fun v hv => ?_, ?_, fun τ hτ e => ?_⟩
  · rw [hs, ← h5]; exact N27_1.CurveSplit.run_part0 A ⟨hmem.1.le, hmem.2.le⟩ hv
  · rw [hs, hrun]; exact N27_1.PrefixState.finish_prefixTo hg.2.1 s
  · have h7 : τ ∈ A.times (pt ((coordinateRay A).η s)) := ⟨hτ, e.trans hrun⟩
    have h8 : A.times (pt ((coordinateRay A).η s)) = {(coordinateRay A).capTime A s} := hst
    rwa [h8] at h7

/-- **The core.** -/
theorem core (hI : I.marked) (hsep : I.separated) (hmark : I.stubMark) {a : Passage} (hc : Cuts a.pos) (hA : a.lifts A)
    (hg : stubGeometry A) {s : ℝ} (hst : singleTip A s) (hs : I.stub = orderedPrefix A s) (hne : A.start ≠ A.finish)
    (hexit : t₂ = A.firstTime (frontier I.outer.region)) (h12 : (coordinateRay A).capTime A s < t₂) (h2 : t₂ < 1)
    (hin : ∀ t ∈ Ico ((coordinateRay A).capTime A s) t₂, A.run t ∈ I.outer.region) (hout : A.run t₂ ∉ I.outer.region)
    (htail : A.part t₂ 1 = I.outer.paths.1.between (A.run t₂) pole) {θ : ℝ} (hθ : θ ∈ I.outer.receivers false)
    (ht : Tendsto (fun t => InverseOn I.outer.diskChart disc (A.run t)) (𝓝[<] t₂) (𝓝 (pt (cis θ)))) :
    ∃ n : ℤ, ∃ a₁ a₂ : ℝ, ∃ β₁ : ℝ → ℂ,
      Lifted { I with driver := I.driver + n * fullTurn, force := I.force + n * fullTurn } false A a₁ a₂ β₁ ∧
      ∀ u ∈ Ioc (0:ℝ) 1, ∀ y ∈ Icc (I.force + n * fullTurn - fullTurn) (I.force + n * fullTurn), β₁ u ≠ (y : ℂ) * Complex.I := by
  obtain ⟨σ, H⟩ := exists_setup hI hsep hc hA hg hst hs
  obtain ⟨m₁, m₂, K⟩ := exists_marks hmark
  obtain ⟨β, W, hb, he⟩ := exists_way hI hc hA hg hst hs h12 h2 hin hout
  set t₁ := (coordinateRay A).capTime A s with ht₁
  obtain ⟨q, hq⟩ := W.lands hI he ht
  set j : ℤ := I.outer.offsets false - q with hj
  set β' : ℝ → ℂ := fun t => deck j (β t) with hβ'
  have W' : Way I A t₁ t₂ β' := W.move j
  obtain ⟨n, hn⟩ := W'.driver H K
  have hang : I.edgeAngle (β' 1).im = θ + fullTurn * I.outer.offsets false := by
    have h3 := N79_1Pos.edge_turns hI (β 1).im (-j)
    rw [show (β' 1).im = (β 1).im - fullTurn * ((-j : ℤ) : ℝ) by rw [hβ', deck_im]; push_cast; ring, h3, hq, hj]
    push_cast; ring
  have htip : ∀ u ∈ Ioc (0:ℝ) 1, I.logPoint (β' u) ≠ I.stub.finish := fun u hu e => by
    have huI := Ioc_subset_Icc_self hu
    rw [W'.reads u huI, H.tip] at e
    exact (W'.after hu.1).ne' (H.single _ (Ioo_subset_Icc_self (W'.time H.mem.1 huI)) e)
  have hmove : ∀ (y : ℝ) (i : ℤ), deck i (((y + n * fullTurn : ℝ) : ℂ) * Complex.I) = deck (i + n) ((y : ℂ) * Complex.I) := fun y i => by
    simp only [deck]; push_cast; ring
  refine ⟨n, t₁, t₂, β', ⟨hne, ⟨H.mem.1.le, h12.le, h2.le⟩, ?_, hexit, ?_, W'.cont, W'.inj H K, ?_, W'.re, fun u hu => ?_, ?_, fun u hu i e => ?_,
    W'.reads, ?_⟩, fun u hu y hy => W'.base H K hn hu ?_⟩
  · refine (N47_4Fin.firstTime_eq (Ioo_subset_Icc_self H.mem) H.tip.symm fun v hv e => hv.2.ne ?_).symm
    exact H.single v ⟨hv.1, hv.2.le.trans H.mem.2.le⟩ (e.trans H.tip)
  · simpa using htail
  · rw [hn, deck_axis]
    show ((I.driver + fullTurn * n : ℝ) : ℂ) * Complex.I = ((I.driver + n * fullTurn : ℝ) : ℂ) * Complex.I
    rw [mul_comm fullTurn]
  · rw [hβ', deck_re]; exact (hb u hu).ne
  · show (deck j (β 1)).re = I.modulus
    rw [deck_re]; exact he
  · cases e with
    | false =>
      show β' u ≠ deck i (((I.driver + n * fullTurn : ℝ) : ℂ) * Complex.I)
      rw [hmove]
      intro h3
      refine htip u (Ioo_subset_Ioc_self hu) ?_
      rw [h3, logPoint_deck]; exact hI.2.2.2.2.2.1
    | true =>
      show β' u ≠ deck i (((I.force + n * fullTurn : ℝ) : ℂ) * Complex.I)
      rw [hmove]; exact W'.force H K hu _
  · refine ⟨⟨β' 1, ?_, rfl⟩, ?_⟩
    · show (deck j (β 1)).re = I.modulus
      rw [deck_re]; exact he
    · show I.edgeAngle (β' 1).im - fullTurn * I.outer.offsets false ∈ I.outer.receivers false
      rw [hang, add_sub_cancel_right]; exact hθ
  · rw [mul_comm fullTurn]; exact hy

end IGBlueprint.Lib.N78_FlfFin

import IGBlueprint.Lib.N78_MxjArr

/-!
# Node 78.1, `CrossStep`: the lift of the path which is drawn again

`offs I m k`: the cut with the number `k` of turns for the receiver of colour `m`. `second_lift`, `first_lift`: from the limit of the disk coordinate at the
arrival the path has a lift which lands in the receiver up to a number `k` of turns. `same_end`: this number is 0 if the two ends are less than a turn apart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N78_Mxj
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_CrossPath (Lifted startPt)
open IGBlueprint.Lib.N78_SexFin (CutOf PairOf Exits Rise)
open IGBlueprint.Lib.N78_FlfFin (Way deck_axis deck_re deck_zero deck_deck logPoint_deck)

attribute [-instance] IGBlueprint.curveTopology

variable {I : AnnularCut} {X : Curve} {y : DirectedPair} {a b : Passage} {s t₁ t₂ τ : ℝ} {β : ℝ → ℂ}

/-- The cut with another offset of the receiver of colour `m`. -/
def offs (I : AnnularCut) (m : Bool) (k : ℤ) : AnnularCut :=
  { I with outer := { I.outer with offsets := fun j => if j = m then k else I.outer.offsets j } }

theorem offs_self (I : AnnularCut) (m : Bool) : offs I m (I.outer.offsets m) = I := by
  have h : (fun j => if j = m then I.outer.offsets m else I.outer.offsets j) = I.outer.offsets := funext fun j => by
    by_cases h : j = m
    · rw [h]; simp
    · simp [h]
  unfold offs; rw [h]

theorem offs_cut (h : CutOf I X s) (m : Bool) (k : ℤ) : CutOf (offs I m k) X s := ⟨h.stub, h.time, h.marked, h.sep, h.marks⟩

/-- The lift of the held path does not see the offset of the other one. -/
theorem offs_held {m : Bool} (h : Lifted I (!m) X t₁ t₂ β) (k : ℤ) : Lifted (offs I m k) (!m) X t₁ t₂ β := by
  cases m <;>
  exact ⟨h.ne, h.times, h.first, h.exit, h.tail, h.cont, h.inj, h.start, h.closed, h.before, h.finish, h.off, h.reads, h.lands⟩

/-- The two ends are at the same height. -/
theorem same_end (hI : I.marked) {u v : ℝ} {k : ℤ} (h : I.edgeAngle v = I.edgeAngle u + fullTurn * k) (hc : |v - u| < fullTurn) : k = 0 := by
  have hT : 0 < fullTurn := N79_1Pos.turn_pos
  have h1 := N79_1Pos.edge_turns hI u (-k)
  have h2 : v = u - fullTurn * ((-k : ℤ) : ℝ) := (AnnularCut.edgeAngle_mono I hI).injective (by rw [h, h1]; push_cast; ring)
  have h3 : v - u = fullTurn * k := by rw [h2]; push_cast; ring
  rw [h3, abs_mul, abs_of_pos hT] at hc
  have h4 : |(k:ℝ)| < 1 := by
    by_contra h5
    nlinarith [not_lt.1 h5]
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)

/-- **The lift of the second path.** -/
theorem second_lift (hC : CutOf I y.1 s) (hP : PairOf a b y s) (htip : (orderedPrefix y.1 s).finish ∉ y.2.trace)
    (hone : ∃ t : ℝ, y.2.times (startPt I true) = {t}) (hL : Leave I.outer.region y.2 τ)
    (htail : y.2.part τ 1 = I.outer.paths.2.between (y.2.run τ) pole) {L : ℂ}
    (hlim : Tendsto (fun t => coord I (y.2.run t)) (𝓝[<] τ) (𝓝 (Complex.exp L)))
    (hθ : L.im - fullTurn * I.outer.offsets true ∈ I.outer.receivers true) :
    ∃ k : ℤ, ∃ t₁ : ℝ, ∃ β : ℝ → ℂ, Lifted (offs I true (I.outer.offsets true + k)) true y.2 t₁ τ β ∧ I.edgeAngle (β 1).im = L.im + fullTurn * k := by
  have hmk := hC.marked
  obtain ⟨t₁, ht₁⟩ := hone
  have hmem : t₁ ∈ y.2.times (startPt I true) := by rw [ht₁]; rfl
  have hOin : startPt I true ∈ I.outer.region := by
    refine hmk.2.1 fun h => connectedComponentIn_subset _ _ h ?_
    obtain ⟨m₁, -, ⟨-, -, -, h2⟩, -, -⟩ := hC.marks
    obtain ⟨h3, h4⟩ := h2 I.force ⟨by linarith [hC.sep.1], le_rfl⟩
    exact ⟨_, h3, h4.symm⟩
  have hlt : t₁ < τ := not_le.1 fun hle => hL.off t₁ ⟨hle, hmem.1.2⟩ (hmem.2 ▸ hOin)
  have hE : Exits I y t₁ τ := by
    refine ⟨ht₁, hlt, hL.lt.le, fun u hu => hL.inside _ ⟨add_nonneg hmem.1.1 (mul_nonneg (sub_pos.2 hlt).le hu.1), ?_⟩⟩
    have := mul_lt_mul_of_pos_left hu.2 (sub_pos.2 hlt)
    linarith
  obtain ⟨β, R⟩ := N78_SexFin.exists_lift IGBlueprint.Lib.N78_SexSid.sideStep IGBlueprint.Lib.N78_SexMrk.markStep hC hP hE hL.lt (hL.off τ ⟨le_rfl, hL.lt.le⟩) (hC.stub ▸ htip)
  have W : Way I y.2 t₁ τ β := ⟨hlt, hL.lt, R.cont, R.closed, by rw [R.start]; simp, R.reads, R.free⟩
  obtain ⟨k, hk⟩ := way_lands hmk W R.finish hlim
  refine ⟨k, t₁, β, ?_, hk⟩
  have R' : Rise (offs I true (I.outer.offsets true + k)) y.2 t₁ τ β := ⟨R.cont, R.inj, R.start, R.closed, R.before, R.finish, R.off, R.reads, R.free⟩
  have hE' : Exits (offs I true (I.outer.offsets true + k)) y t₁ τ := ⟨hE.once, hE.lt, hE.le_one, hE.inside⟩
  refine R'.lifted hP.second hE' hL.exit.symm htail ?_
  show I.edgeAngle (β 1).im - fullTurn * ((I.outer.offsets true + k : ℤ) : ℝ) ∈ I.outer.receivers true
  rw [hk]
  convert hθ using 1
  push_cast; ring

/-- **The lift of the first path**, and it keeps off the inner edge below the force. -/
theorem first_lift (hC : CutOf I y.1 s) (hP : PairOf a b y s) (hL : Leave I.outer.region y.1 τ)
    (htail : y.1.part τ 1 = I.outer.paths.1.between (y.1.run τ) pole) {L : ℂ}
    (hlim : Tendsto (fun t => coord I (y.1.run t)) (𝓝[<] τ) (𝓝 (Complex.exp L)))
    (hθ : L.im - fullTurn * I.outer.offsets false ∈ I.outer.receivers false) :
    ∃ k : ℤ, ∃ t₁ : ℝ, ∃ β : ℝ → ℂ, Lifted (offs I false (I.outer.offsets false + k)) false y.1 t₁ τ β ∧ I.edgeAngle (β 1).im = L.im + fullTurn * k ∧
      ∀ u ∈ Ioc (0:ℝ) 1, ∀ v ∈ Icc (I.force - fullTurn) I.force, β u ≠ (v : ℂ) * Complex.I := by
  have hI := hC.marked
  have hc := (N77_2Fin.cuts_of_ordered hP.lifts).1
  obtain ⟨σ, H⟩ := N78_FlfFin.exists_setup hI hC.sep hc hP.lifts.1 hP.geo hP.tip hC.stub
  obtain ⟨m₁, m₂, K⟩ := N78_FlfFin.exists_marks hC.marks
  have hmem := H.mem
  have h12 : (coordinateRay y.1).capTime y.1 s < τ := by
    refine not_le.1 fun hle => hL.off _ ⟨hle, hmem.2.le⟩ ?_
    rw [← H.tip]
    exact hI.2.1 fun h3 => connectedComponentIn_subset _ _ h3 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨β₀, W₀, hb₀, he₀⟩ := N78_FlfFin.exists_way hI hc hP.lifts.1 hP.geo hP.tip hC.stub h12 hL.lt
    (fun t ht => hL.inside t ⟨hmem.1.le.trans ht.1, ht.2⟩) (hL.off τ ⟨le_rfl, hL.lt.le⟩)
  set t₁ := (coordinateRay y.1).capTime y.1 s with ht₁
  obtain ⟨n, hn⟩ := W₀.driver H K
  set β : ℝ → ℂ := fun t => deck (-n) (β₀ t) with hβ
  have W : Way I y.1 t₁ τ β := W₀.move (-n)
  have h0 : β 0 = deck 0 ((I.driver : ℂ) * Complex.I) := by
    show deck (-n) (β₀ 0) = _
    rw [hn, deck_deck, neg_add_cancel]
  have h1 : (β 1).re = I.modulus := by show (deck (-n) (β₀ 1)).re = _; rw [deck_re]; exact he₀
  obtain ⟨k, hk⟩ := way_lands hI W h1 hlim
  refine ⟨k, t₁, β, ⟨?_, ⟨hmem.1.le, h12.le, hL.lt.le⟩, ?_, hL.exit.symm, htail, W.cont, W.inj H K, ?_, W.re, fun u hu => ?_, h1, fun u hu i e => ?_,
    W.reads, ⟨⟨β 1, h1, rfl⟩, ?_⟩⟩, hk, fun u hu v hv => W.base H K h0 hu (by simpa using hv)⟩
  · rw [hP.first.1, hP.first.2.1]; exact OnePoint.coe_ne_infty _
  · refine (N47_4Fin.firstTime_eq (Ioo_subset_Icc_self hmem) H.tip.symm fun v hv e => hv.2.ne ?_).symm
    exact H.single v ⟨hv.1, hv.2.le.trans hmem.2.le⟩ (e.trans H.tip)
  · rw [h0, deck_zero]; rfl
  · show (deck (-n) (β₀ u)).re ≠ _
    rw [deck_re]; exact (hb₀ u hu).ne
  · cases e with
    | false =>
      intro h3
      have h4 := W.reads u (Ioo_subset_Icc_self hu)
      rw [show β u = deck i ((I.driver : ℂ) * Complex.I) from h3, logPoint_deck, hI.2.2.2.2.2.1, H.tip] at h4
      exact (W.after hu.1).ne' (H.single _ (Ioo_subset_Icc_self (W.time hmem.1 (Ioo_subset_Icc_self hu))) h4.symm)
    | true => exact W.force H K hu _
  · show I.edgeAngle (β 1).im - fullTurn * ((I.outer.offsets false + k : ℤ) : ℝ) ∈ I.outer.receivers false
    rw [hk]
    convert hθ using 1
    push_cast; ring

end IGBlueprint.Lib.N78_Mxj

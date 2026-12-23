import IGBlueprint.Lib.N72_8FinRidStg
import IGBlueprint.Lib.N59_1FinTrkPos
import IGBlueprint.Lib.N77_3FinInner
import IGBlueprint.Lib.N42_1FinZero

/-!
# Node 72.8, `CutSample`: the slit chart at a cut

`Cu`: a strand of a walk and a cut `σ` inside it, over the half-plane. `Cu.fit'`: the state at the cut (chart, word, past). `Cu.trace`: its past is the walk up to the cut.
`Cu.cht`: its chart is a slit chart, with an argument which vanishes at the free points. `Cu.comp`: its image is the component of the complement of the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tcs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate FarTame zipMap zipArg zip_plate pt_zip)
open IGBlueprint.Lib.N59_1Fin (Chart Slit zip_view)
open IGBlueprint.Lib.N72_8Fin.Rid (Go)
open QuantumZipper (Hbar)

/-- **A strand of the walk `R`** (from `s₀` to `s₁`, in the state with the chart `f`, the past `q`, the word `w`, the last angle `l` and the field `h`) **and the cut `σ`** inside
it, at the time `v` of the walk. -/
structure Cu (k : ℝ) (b : Steps) (u : BoundaryPlan) (G : HField) (R : Curve) (i : BoundaryTurn) (f : SphereMap) (q : Curve) (w : Word) (l : ℝ) (h : HField) (X : Stage)
    (S : ℝ≥0∞) (f₁ : ℂ → ℂ) (θ₁ : ℂ → ℝ) (s₀ s₁ v : ℝ) (σ : ℝ≥0) : Prop where
  hk : flowing k
  hb : b.valid
  ang : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π
  mem : i ∈ u
  simple : R.Simple
  fit : Fit k b u f q w l
  ok : StrandOK k (turnW k w (i.θ - l)) X
  go : Go R s₀ s₁ f X S
  past : q = R.part 0 s₀
  eq : ∀ z ∈ Hbar, pt (f₁ z) = f (pt z)
  plate : Plate f₁ θ₁
  tame : ∀ e, FarTame e f₁ θ₁
  fld : h = coordField hWin f₁ θ₁ (chi k) G
  pos : 0 < σ
  lt : (σ : ℝ≥0∞) < S
  at_ : R.run v = f (pt (X.η σ))
  hv : v ∈ Ioo s₀ s₁
  up : R.run v ∈ half

namespace Cu

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {G : HField} {R : Curve} {i : BoundaryTurn} {f : SphereMap} {q : Curve} {w : Word} {l : ℝ} {h : HField} {X : Stage}
  {S : ℝ≥0∞} {f₁ : ℂ → ℂ} {θ₁ : ℂ → ℝ} {s₀ s₁ v : ℝ} {σ : ℝ≥0}
variable (C : Cu k b u G R i f q w l h X S f₁ θ₁ s₀ s₁ v σ)
include C

theorem life : (σ : ℝ≥0∞) < X.life := C.lt.trans_le C.go.life
theorem v0 : 0 < v := C.go.zero_le.trans_lt C.hv.1
theorem v1 : v < 1 := C.hv.2.trans_le C.go.le_one

/-- The time of the walk at a time of the strand. -/
theorem fwd {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ S) : ∃ o ∈ Icc s₀ s₁, R.run o = f (pt (X.η s)) := by
  obtain ⟨κ, -, -, -, h4⟩ := C.go.clk s hs
  obtain ⟨h5, h6⟩ := h4 s ⟨s.coe_nonneg, le_rfl⟩
  exact ⟨_, h5, by rw [h6, Real.toNNReal_coe]⟩

theorem uniq {o o' : ℝ} (ho : o ∈ Icc s₀ s₁) (ho' : o' ∈ Icc s₀ s₁) (e : R.run o = R.run o') : o = o' :=
  C.simple ⟨C.go.zero_le.trans ho.1, ho.2.trans C.go.le_one⟩ ⟨C.go.zero_le.trans ho'.1, ho'.2.trans C.go.le_one⟩ e

/-- The order of the two clocks. -/
theorem lt_iff {s s' : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ S) (hs' : (s' : ℝ≥0∞) ≤ S) {o o' : ℝ} (ho : o ∈ Icc s₀ s₁) (ho' : o' ∈ Icc s₀ s₁) (e : R.run o = f (pt (X.η s)))
    (e' : R.run o' = f (pt (X.η s'))) : o < o' ↔ s < s' := by
  have hm : ((max s s' : ℝ≥0) : ℝ≥0∞) ≤ S := by rcases max_choice s s' with h | h <;> rw [h] <;> assumption
  obtain ⟨κ, -, h2, -, h4⟩ := C.go.clk _ hm
  have hI : (s : ℝ) ∈ Icc (0 : ℝ) (max s s' : ℝ≥0) := ⟨s.coe_nonneg, by exact_mod_cast le_max_left _ _⟩
  have hI' : (s' : ℝ) ∈ Icc (0 : ℝ) (max s s' : ℝ≥0) := ⟨s'.coe_nonneg, by exact_mod_cast le_max_right _ _⟩
  have a1 : κ s = o := C.uniq (h4 _ hI).1 ho (by rw [(h4 _ hI).2, e, Real.toNNReal_coe])
  have a2 : κ s' = o' := C.uniq (h4 _ hI').1 ho' (by rw [(h4 _ hI').2, e', Real.toNNReal_coe])
  rw [← a1, ← a2, h2.lt_iff_lt hI hI', NNReal.coe_lt_coe]

theorem hvI : v ∈ Icc s₀ s₁ := Ioo_subset_Icc_self C.hv

theorem start : R.run s₀ = f (pt (X.η 0)) := by rw [C.go.start, C.ok.reg.gen.1.1]

/-- The strand time at a time of the walk. -/
theorem bwd {o : ℝ} (ho : o ∈ Ico s₀ s₁) : ∃ s : ℝ≥0, (s : ℝ≥0∞) < S ∧ R.run o = f (pt (X.η s)) := by
  rcases ho.1.eq_or_lt with rfl | h1
  · exact ⟨0, bot_le.trans_lt C.lt, C.start⟩
  · obtain ⟨s, -, h2, h3⟩ := C.go.hit o ⟨h1, ho.2⟩
    exact ⟨s, h2, h3⟩

theorem ordered : (turnW k w (i.θ - l)).ordered := turnW_ordered C.fit.ord _

theorem piece : Piece k (turnW k w (i.θ - l)) (X.zipChart σ) (X.segment σ) (X.reword (turnW k w (i.θ - l)) σ) :=
  C.ok.reg.pieceAll C.hk C.ordered C.ok.pos C.life.le

theorem exp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ (X.segment σ).trace → f (realPt x) ∉ q.trace := fun s x hx hm => by
  obtain ⟨r, hr, e⟩ := segment_pt C.ok.reg σ hm
  exact C.fit.exp_strand C.hk.1 C.mem C.ok ((ENNReal.coe_le_coe.2 hr).trans C.life.le) hx (OnePoint.coe_injective e).symm

/-- **The state at the cut.** -/
theorem fit' : Fit k b u (f ∘ X.zipChart σ) (q.join ((X.segment σ).map f)) (X.reword (turnW k w (i.θ - l)) σ) i.θ :=
  C.fit.step C.hk.1 C.ang C.mem C.piece C.exp

theorem seg_iff {p : Sph} : p ∈ f '' (X.segment σ).trace ↔ p ∈ R.run '' Icc s₀ v := by
  constructor
  · rintro ⟨_, hp, rfl⟩
    obtain ⟨r, hr, rfl⟩ := segment_pt C.ok.reg σ hp
    have h1 : (r : ℝ≥0∞) ≤ S := (ENNReal.coe_le_coe.2 hr).trans C.lt.le
    obtain ⟨o, ho, e⟩ := C.fwd h1
    refine ⟨o, ⟨ho.1, not_lt.1 fun hlt => ?_⟩, e⟩
    exact absurd ((C.lt_iff C.lt.le h1 C.hvI ho C.at_ e).1 hlt) (not_lt.2 hr)
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨s, h1, e⟩ := C.bwd ⟨ho.1, ho.2.trans_lt C.hv.2⟩
    refine ⟨_, mem_segment C.ok.reg σ (r := s) (not_lt.1 fun hlt => ?_), e.symm⟩
    exact absurd ((C.lt_iff C.lt.le h1.le C.hvI ⟨ho.1, ho.2.trans C.hv.2.le⟩ C.at_ e).2 hlt) (not_lt.2 ho.2)

/-- **Its past is the walk up to the cut.** -/
theorem trace : (q.join ((X.segment σ).map f)).trace = (R.part 0 v).trace := by
  have g := C.piece.geo
  rw [(C.fit.geo.append g.start g.sub g.simple g.inc C.exp).2.2.1, C.past, N47_3Fin.trace_part R le_rfl C.go.zero_le (C.go.lt.le.trans C.go.le_one),
    N47_3Fin.trace_part R le_rfl C.v0.le C.v1.le, ← Icc_union_Icc_eq_Icc C.go.zero_le C.hv.1.le, image_union]
  congr 1
  ext p; exact C.seg_iff

/-- The argument of the slit chart. -/
theorem view : Plate (f₁ ∘ zipMap X σ) (fun z => θ₁ (zipMap X σ z) + zipArg X σ z) ∧ ∀ e, FarTame e (f₁ ∘ zipMap X σ) fun z => θ₁ (zipMap X σ z) + zipArg X σ z :=
  zip_view C.ok.reg C.pos C.life.le C.plate C.tame

theorem at_pt {z : ℂ} (hz : z ∈ Hbar) : pt ((f₁ ∘ zipMap X σ) z) = (f ∘ X.zipChart σ) (pt z) := by
  show pt (f₁ (zipMap X σ z)) = f (X.zipChart σ (pt z))
  rw [C.eq _ ((zip_plate C.ok.reg C.pos C.life.le).maps hz), pt_zip C.piece.geo hz]

theorem cht : Chart 0 (f ∘ X.zipChart σ) (q.join ((X.segment σ).map f)) (f₁ ∘ zipMap X σ) (fun z => θ₁ (zipMap X σ z) + zipArg X σ z)
    {z : ℂ | pt z ∈ (R.part 0 v).trace} where
  geo := C.fit'.geo
  eq z hz := by
    rw [C.at_pt hz]
    generalize (f ∘ X.zipChart σ) (pt z) = p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe y => show _ = pt (y + ((0 : ℝ) : ℂ)); rw [Complex.ofReal_zero, add_zero]; rfl
  plate := C.view.1
  tame := C.view.2
  same z := by rw [Complex.ofReal_zero, sub_zero, C.trace]; rfl

theorem coord {z : ℂ} (hz : z ∈ Hbar) : localCoord (f ∘ X.zipChart σ) z = (f₁ ∘ zipMap X σ) z := by
  show value ((f ∘ X.zipChart σ) (pt z)) = _
  rw [← C.at_pt hz]; rfl

omit C in
theorem up_bar {z : ℂ} (hz : z ∈ H) : z ∈ Hbar := le_of_lt (show (0 : ℝ) < z.im from hz)

theorem zlift : Lift H (localCoord (f ∘ X.zipChart σ)) (fun z => θ₁ (zipMap X σ z) + zipArg X σ z) := by
  refine ⟨C.view.1.lift.1, fun z hz => ?_⟩
  have h1 : localCoord (f ∘ X.zipChart σ) =ᶠ[𝓝 z] f₁ ∘ zipMap X σ := by
    filter_upwards [N1_1.isOpen_H.mem_nhds hz] with y hy using C.coord (up_bar hy)
  rw [h1.deriv_eq]; exact C.view.1.lift.2 z hz

theorem tip : (f ∘ X.zipChart σ) (pt 0) = R.run v := by
  have g := C.piece.geo
  rw [C.fit'.geo.tip, (C.fit.geo.append g.start g.sub g.simple g.inc C.exp).2.1, C.at_, ← g.tip]
  obtain ⟨Z, hZ, hZr⟩ := C.ok.reg.segment_eq σ
  rw [g.tip, hZ, N4_3Rep.finish_ofRaw, hZr]
  simp

theorem sem : N13_1Fin.Sem (f ∘ X.zipChart σ) where
  cont := C.fit'.geo.cont
  injh := C.fit'.geo.inj
  up := fun _ hz => (C.fit'.geo.up hz).1
  diff := C.view.1.hol.congr fun _ hz => C.coord (up_bar hz)

theorem chord : ChordChart (f ∘ X.zipChart σ) ((f ∘ X.zipChart σ) '' half) (R.run v) pole := by
  have h1 := IGBlueprint.Lib.N77_3Fin.Sup.sem_cht C.sem
  rwa [C.tip, C.fit'.geo.inf] at h1

/-- **The image is a component of the complement of the past.** -/
theorem comp : IsComp (half \ (R.part 0 v).trace) ((f ∘ X.zipChart σ) '' half) := by
  have g := C.fit'.geo
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hm : MapsTo (f ∘ X.zipChart σ) half (half \ (R.part 0 v).trace) := by rw [← C.trace]; exact g.up
  refine ⟨(f ∘ X.zipChart σ) (pt Complex.I), hm ⟨_, hI, rfl⟩, subset_antisymm ?_ ?_⟩
  · have hc : IsPreconnected ((f ∘ X.zipChart σ) '' half) := by
      refine IsPreconnected.image ?_ _ (g.cont.mono subset_closure)
      exact (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    exact hc.subset_connectedComponentIn ⟨_, ⟨_, hI, rfl⟩, rfl⟩ hm.image_subset
  · set K := connectedComponentIn (half \ (R.part 0 v).trace) ((f ∘ X.zipChart σ) (pt Complex.I)) with hK
    have hKs : K ⊆ half \ (R.part 0 v).trace := connectedComponentIn_subset _ _
    have hv : ContinuousOn value K := fun p hp => by
      obtain ⟨z, -, rfl⟩ := (hKs hp).1
      exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).continuousWithinAt
    have h1 : value '' K ⊆ (f₁ ∘ zipMap X σ) '' H := by
      refine C.cht.slit.grab (isPreconnected_connectedComponentIn.image _ hv) ?_ ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        obtain ⟨z, hz, rfl⟩ := (hKs hp).1; exact hz
      · rintro _ ⟨p, hp, rfl⟩ hn
        obtain ⟨z, hz, rfl⟩ := (hKs hp).1; exact (hKs hp).2 hn
      · refine ⟨value ((f ∘ X.zipChart σ) (pt Complex.I)), mem_image_of_mem _ (mem_connectedComponentIn (hm ⟨_, hI, rfl⟩)), Complex.I, hI, ?_⟩
        exact (C.coord (up_bar hI)).symm
    intro p hp
    obtain ⟨z, hz, e⟩ := h1 (mem_image_of_mem _ hp)
    obtain ⟨y, -, rfl⟩ := (hKs hp).1
    refine ⟨pt z, ⟨z, hz, rfl⟩, ?_⟩
    rw [← C.at_pt (up_bar hz), e]; rfl

end Cu

end IGBlueprint.Lib.N72_8Fin.Tcs

import IGBlueprint.Lib.N37_4FinTipPin
import IGBlueprint.Lib.N28_2P3Fib
import IGBlueprint.Lib.N30_4FinOwGC

/-!
# Node 37.4: a ray after a time `s` is read from the field in a chart at `s`

`RdAt`: the curve `c` is read from the field `h` in the chart `χ` by the reading function of the chord without forces, for all branches.
`own_sample`: one sample. `own_fibre`: the conditional law given the past.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (F)
open IGBlueprint.Lib.N27_1Fin (Clear)
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N25_6Fin (tm)
open IGBlueprint.Lib.N27_3Fin (Hp Hp_sub trace_of_past clock_of f_punc)
open IGBlueprint.Lib.N28_2P2 (Inlay launchOf)
open IGBlueprint.Lib.N28_2P3 (opn seat sinv_half tail_through hits_edge seg_through seg_good off_edge field_const nest_goal)

/-- Branches of the logarithm and of the angle of the derivative of `χ`. -/
structure Brs (χ : ℂ → ℂ) (Λ : ℂ → ℂ) (α : ℂ → ℝ) : Prop where
  log : DifferentiableOn ℂ Λ H
  exp : ∀ z ∈ H, Complex.exp (Λ z) = χ z
  lift : Lift H χ α

/-- The change of coordinates of the field. -/
def brn (p : Seed) (Λ : ℂ → ℂ) (α : ℂ → ℝ) (z : ℂ) : ℝ := -p.A * (Λ z).im - p.b * (Λ z).re - p.σ * α z

/-- The field `h` in the middle cap of `N` in the chart `χ`, with its additive constant. -/
def fldIn (p : Seed) (N : Nest) (χ Λ : ℂ → ℂ) (α : ℂ → ℝ) {U : Window} (h : Fld U) : Fld N.middle.inside :=
  pin p.q N.middle.inside (pullAdd N.middle.inside χ (brn p Λ α) h)

/-- **The curve `c` is read from the field `h` in the chart `χ`.** -/
def RdAt (p : Seed) (N : Nest) (χ : ℂ → ℂ) {U : Window} (h : Fld U) (c : Curve) : Prop :=
  ∀ Λ α, Brs χ Λ α → fldIn p N χ Λ α h ∈ Vn p.q N.middle.inside ∧ rdr p.q N (fldIn p N χ Λ α h) = c

/-- **The field of the interior test in the inlay** is the field in the chart up to a constant. -/
theorem field_const' {e : PlaneRay} {T τ : ℝ} {p : Seed} {o : Opening} {U : Window} {N N' : Nest} {V : Set ℂ} {c : ℂ} {G χ Λ : ℂ → ℂ}
    {β α : ℂ → ℝ} (hg : e.geometricTo T) (hτ : τ ≤ T) (hp : p.good) (ho : o.a = e.lifted p.ρ τ) (hu : o.usable N') (hN : N.valid)
    (hV : V ⊆ Hp o) (hG : Inlay N V c G β) (hmid : MapsTo G (points N.middle.inside) (points N'.middle.inside))
    (hχ : EqOn (fun z => N27_1Fin.phys (e.trace τ) o (G z)) χ H) (hb : Brs χ Λ α) (hdχ : DifferentiableOn ℂ χ H) (hiχ : InjOn χ H)
    (hO : MapsTo χ H (points U)) (hU : MapsTo (N27_1Fin.phys (e.trace τ) o) (points N'.middle.inside) (points U)) (h : Fld U) :
    ∃ κ : ℝ, coordField N.middle.inside G β (chi p.q) (pullAdd N'.middle.inside (N27_1Fin.phys (e.trace τ) o) (tm p e τ o N') h) =
      shift (pullAdd N.middle.inside χ (brn p Λ α) h) κ := by
  have ho' : IsOpen (χ '' H) := QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hdχ hiχ QuantumZipper.isOpen_H subset_rfl
  have hWp : points (win (χ '' H)) = χ '' H := ho'.interior_eq
  obtain ⟨g, hg1, hg2⟩ : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (χ '' H) ∧ ∀ z ∈ H, g (χ z) = z :=
    ⟨N28_2FinPer.back χ, N28_2FinPer.back_diff hdχ hiχ, fun z hz => N28_2FinPer.back_map hiχ hz⟩
  set l : Sheet := ⟨0, fun w => Λ (g w)⟩ with hl
  have hlO : l.over (win (χ '' H)) := by
    refine ⟨?_, ?_⟩
    · rw [hWp]
      exact hb.log.comp hg1 fun w ⟨z, hz, he⟩ => by rw [← he, hg2 z hz]; exact hz
    · rw [hWp]
      rintro w ⟨z, hz, rfl⟩
      show Complex.exp (Λ (g (χ z))) = χ z - 0
      rw [hg2 z hz, hb.exp z hz, sub_zero]
  have hOU : win (χ '' H) ≤ U := fun w hw => by
    have h1 : w ∈ χ '' H := hWp ▸ hw
    obtain ⟨z, hz, rfl⟩ := h1
    exact hO hz
  have hmO : MapsTo χ H (points (win (χ '' H))) := by rw [hWp]; exact mapsTo_image _ _
  obtain ⟨κ, hκ⟩ := field_const (l := l) (O := win (χ '' H)) hg hτ hp ho hu hN hV hG hmid hχ hb.lift hlO rfl hmO hOU hU h
  refine ⟨κ, hκ.trans ?_⟩
  congr 1
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  have hic : ContinuousOn (l.insertion p) (points (win (χ '' H))) := N28_2Fin.continuousOn_insertion hlO p
  have hαc : ContinuousOn (fun z => -chi p.q * α z) (points N.middle.inside) := continuousOn_const.mul (hb.lift.1.mono hM)
  have h2 := N4_6FieldCompose.pullAdd_comp (U := U) (V := win (χ '' H)) (W := N.middle.inside)
    (f := fun z => z) (g := χ) (a := l.insertion p) (b := fun z => -chi p.q * α z) differentiableOn_id (injOn_id _)
    (fun z hz => hOU hz) hic (hdχ.mono hM) (hiχ.mono hM) (fun z hz => hmO (hM hz)) hαc h
  have h3 : l.field (win (χ '' H)) p h = pullAdd (win (χ '' H)) (fun z => z) (l.insertion p) h := N27_5Fin.add_regular hOU hic h
  show pullAdd N.middle.inside χ (fun z => -chi p.q * α z) _ = _
  rw [h3, h2]
  refine N4_6FieldRead.pullAdd_congr_on h (fun z _ => rfl) fun z hz => ?_
  show -p.A * (Λ (g (χ z))).im - p.b * (Λ (g (χ z))).re + -chi p.q * α z = brn p Λ α z
  rw [hg2 z (hM hz)]
  show _ = -p.A * (Λ z).im - p.b * (Λ z).re - chi p.q * α z
  ring

/-- **One sample.** The curve and the field of the interior test are the ones of a chord which is read in the inlay `G`: then the ray after the time
`τ` is read from the field in the chart `χ`. -/
theorem own_sample {U V : Window} {p : Seed} {e a : PlaneRay} {T τ : ℝ} {o : Opening} {W : Set ℂ} {N N' : Nest} {G χ : ℂ → ℂ} {β : ℂ → ℝ} {c : ℂ}
    (hp : p.good) (hg : e.geometricTo T) (hτ : τ ≤ T) (ho : o.a = e.lifted p.ρ τ) (hu : o.usable N') (hN : N.valid) (hwr : o.word.ready)
    (hW : W ⊆ Hp o) (hG : Inlay N W c G β) (hχ : EqOn (fun z => N27_1Fin.phys (e.trace τ) o (G z)) χ H) (hdχ : DifferentiableOn ℂ χ H)
    (hiχ : InjOn χ H) (hO : MapsTo χ H (points U))
    (hmap : MapsTo (N27_1Fin.phys (e.trace τ) o) (closure (points N'.outer.inside)) (points U ∩ points V))
    (hin : MapsTo G (closure (points N.inner.inside)) (points N'.inner.inside ∪ Complex.ofReal '' Ioo N'.inner.l N'.inner.r))
    (hmid : MapsTo G (points N.middle.inside) (points N'.middle.inside)) {h : Fld U}
    (ha : a.absolute τ = e.absolute τ) (hA : Adm p V a) (hS : τ < a.exitTime V) {w : Curve × HField}
    (hs : w.1.Simple) (hc : halfChord w.1)
    (hL : rdr p.q N ((launchOf o.word G β).localField N p.q w.2) = (launchOf o.word G β).segment N w.1 ∧
      (launchOf o.word G β).localField N p.q w.2 ∈ Vn p.q N.middle.inside)
    (he : o.fromExit N' p τ (a, h) = (w.1.through N'.inner.edge.trace, restrictField N'.middle.inside w.2)) :
    ((launchOf o.word G β).segment N (N28_2P3.tail o a τ (a.exitTime V))).finish ∈ N.inner.edge.trace ∧
      RdAt p N χ h ((launchOf o.word G β).segment N (N28_2P3.tail o a τ (a.exitTime V))) := by
  have hz : 0 < o.z.im := (N24_1Fin.geo_of_valid hu.1).z_pos
  have hN' := hu.2.1
  have hWH : W ⊆ H := hW.trans (Hp_sub o)
  set B := launchOf o.word G β with hB
  have hBv : B.valid N := hG.valid hN hWH hwr
  have hoff : ∀ y ∈ closure (onSphere N.inner.inside), B.embed y ∉ N'.inner.edge.trace := off_edge hN hN' hin
  have hE : IsClosed N'.inner.edge.trace := (N37_3.isCompact_trace _).isClosed
  have hga : a.geometricTo (a.exitTime V) := hA.2.1.1
  have htr : a.trace τ = e.trace τ := trace_of_past ha
  have hUa : a.U τ = e.U τ := by
    have h1 := congrArg (fun b : PlaneRay => b.U τ) ha
    have h2 : a.U (min τ τ) = e.U (min τ τ) := h1
    rwa [min_self] at h2
  obtain ⟨-, hlt, hedge, hclos⟩ := clock_of hga hS hz (o := o) (by rw [ho, hUa]; rfl) hN' hA.1.1
    (V := V) fun z hz' => by
      show F (a.trace τ) (o.f z) ∈ points V
      rw [htr]; exact (hmap hz').2
  obtain ⟨q, hq, hqu, hthr, hhit⟩ := tail_through hz hS (hga.2.2.2 τ hS.le).2.2.1 hlt hedge fun t ht => (hclos t ht).1
  set d := N28_2P3.tail o a τ (a.exitTime V) with hd
  have he1 : d.through N'.inner.edge.trace = w.1.through N'.inner.edge.trace := hthr.trans (congrArg Prod.fst he)
  have hd0 : d.start = pt 0 := by
    have h1 : (d.part 0 (d.firstTime N'.inner.edge.trace)).start = (w.1.part 0 (w.1.firstTime N'.inner.edge.trace)).start :=
      congrArg Curve.start he1
    rw [N1_1J.part_start, N1_1J.part_start] at h1
    exact h1.trans hc.1
  have hdH : d.trace ⊆ closure half := by
    rw [hq, N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    rw [hqu]
    refine sinv_half hz (N27_1Fin.inward_tip_spec hga ?_).1
    have hb' : 0 ≤ a.exitTime V - τ := (sub_pos.2 hS).le
    rw [Real.coe_toNNReal _ (mul_nonneg hb' u.2.1)]
    nlinarith [u.2.2]
  obtain ⟨y, hy, hyE⟩ := not_disjoint_iff.1 hhit
  have h1 := seg_through hN hBv hE hoff hd0 hdH (hits_edge hN hBv hd0 hdH hy fun ⟨x, hx, hxy⟩ => hoff x hx (hxy ▸ hyE))
  have h2 := seg_through hN hBv hE hoff hc.1 hc.2.2 (hits_edge hN hBv hc.1 hc.2.2 (y := pole)
    ⟨1, ⟨zero_le_one, le_rfl⟩, hc.2.1⟩ fun h => hBv.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset hN) h))
  have hseg : B.segment N d = B.segment N w.1 := by rw [← h1, he1, h2]
  obtain ⟨-, g2⟩ := seg_good hN hBv hs hc
  rw [hseg]
  refine ⟨g2, fun Λ α hb => ?_⟩
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  obtain ⟨κ, hκ⟩ := field_const' hg hτ hp ho hu hN hW hG hmid hχ hb hdχ hiχ hO
    (fun z hz' => (hmap (subset_closure (N4_1.middle_subset_outer hN' hz'))).1) h
  have h3 : pullAdd N'.middle.inside (N27_1Fin.phys (e.trace τ) o) (tm p e τ o N') h = restrictField N'.middle.inside w.2 :=
    (N27_3Fin.Seat.read_eq (x' := (a, h)) ha hg hτ).symm.trans (congrArg Prod.snd he)
  have h4 : B.localField N p.q w.2 = shift (pullAdd N.middle.inside χ (brn p Λ α) h) κ := by
    rw [← hκ, h3]
    exact (N14_1.coordField_restrict_ambient (N4_1.inside_le_hWin hN'.2.1) (chi p.q) (hG.holo.mono hM)
      (hG.bij.injOn.mono hM) hmid (hG.lift.1.mono hM) w.2).symm
  have h5 : fldIn p N χ Λ α h = B.localField N p.q w.2 := by
    unfold fldIn
    rw [h4]
    exact pin_shift (rim_cap hN.2.1) (h4 ▸ hL.2)
  rw [h5]
  exact ⟨hL.2, hL.1⟩

end IGBlueprint.Lib.N37_4Fin

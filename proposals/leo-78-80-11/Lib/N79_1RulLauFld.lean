import IGBlueprint.Lib.N79_1RulLauPck
import IGBlueprint.Lib.N79_1PosInsRng
import IGBlueprint.Lib.N46_3FinRdXTrc
import IGBlueprint.Lib.N43_5FinWnd

/-!
# `HeightsStep`: its two open parts

* `EdgeFieldStep` (**open**): almost every field has the heights of a flow line at each line of the edge, in the sense of traces, also at contacts.
* `EdgeMeanStep` (**open**): the window off a line of the edge has a mean, that is, the line is a local set.

`HeightsStep` from these two is in `N79_1RulLauHgt`. `edge_rim`: a chart at a line of the edge, read in the window, also at contacts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Rul.Lau

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai IGBlueprint.Lib.N79_1Rul.Ray
open IGBlueprint.Lib.N79_1Pos (corr)
open IGBlueprint.Lib.N79_1PosSta (map_facts)
open IGBlueprint.Lib.N79_1Rul.Gro (ringW ring_map)
open IGBlueprint.Lib.N46_3Fin.RdX (Tr)
open IGBlueprint.Lib.N26_2 (chartBound isOpen_halfDisk halfDisk_mono)

/-- **The field at a line of the edge.** With the true turn `S` of the secants (`Heights`) the field `h` itself has the heights of a flow line on both
sides, in all charts, also at contacts with the inner edge. -/
def FieldAt (p : PairParameters) (I : AnnularCut) (s : Bool) (L : Curve) (h : Fld I.window) : Prop :=
  ∃ S : ℝ → ℝ → ℝ, liftedSecants (Ico 0 1) (fun t => value (L.run t)) S ∧ (∀ t ∈ Ioo (0 : ℝ) 1, |S 0 t| ≤ π / 2) ∧
    ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (α : ℂ → ℝ), Rim I L e 0 1 r f → Turns L e 0 1 r f S T α →
      ∃ r' ∈ Ioc 0 r, ∀ u ∈ Ioo 0 r', Tr u (fun _ => Rai.level p s e)
        (coordField (hCap u) (fun w => look I (f w)) (fun w => chi p.q * α w - corr p I (f w)) 1 h)

/-- **Open.** The heights of the field itself at a line of the edge. No mean, no held line. -/
def EdgeFieldStep : Prop := InAll fun p I second => ∀ D : Seat, D.ok p I (!second) →
  ∀ᵐ h ∂I.gaussian p, FieldAt p I (!second) (D.line p I (!second) h) h

/-- **Open.** A line of the edge is a local set of the field of the cut. No heights. -/
def EdgeMeanStep : Prop := InAll fun p I second => ∀ D : Seat, D.ok p I (!second) → ∃ N : Fld I.window → Fld I.window,
  LocalMean (bg p I) (I.gaussian p) (fun h => h) (fun h => off I (D.line p I (!second) h)) N

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {L : Curve} {e : Side} {r c ε : ℝ} {f : ℂ → ℂ}

/-- **A chart near its wall point**, read in the window. The wall point may lie on the inner edge. -/
theorem edge_rim (hI : I.marked) (h : Rim I L e 0 1 r f) :
    ∃ ρ ∈ Ioo 0 r, (∀ z ∈ closure (halfDisk ρ), |(f z).im - (f ((0 : ℝ) : ℂ)).im| < 1) ∧ InjOn (fun w => look I (f w)) (halfDisk ρ) ∧
      ∀ u ∈ Ioc 0 ρ, bankChart (points (off I L)) u fun w => look I (f w) := by
  obtain ⟨hr, hc, hi, hd, hm, hs, -⟩ := h
  have h00 : ((0 : ℝ) : ℂ) ∈ closure (halfDisk r) := real_mem hr ⟨by linarith, hr.le⟩
  obtain ⟨δ, hδ, hb1⟩ := Metric.continuousWithinAt_iff.1 (hc _ h00) 1 one_pos
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (δ / 2) (r / 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min (by linarith) (by linarith)
  have hρ1 : ρ < δ := by rw [hρ]; linarith [min_le_left (δ / 2) (r / 2)]
  have hρ2 : ρ < r := by rw [hρ]; linarith [min_le_right (δ / 2) (r / 2)]
  have him : ∀ z ∈ closure (halfDisk ρ), |(f z).im - (f ((0 : ℝ) : ℂ)).im| < 1 := fun z hz => by
    have h1 := hb1 (closure_mono (halfDisk_mono hρ2.le) hz) (by
      rw [Complex.ofReal_zero, dist_zero_right]; exact (N27_6Fin.clHalf_sub hz).2.trans_lt hρ1)
    rw [dist_eq_norm] at h1
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans_lt h1
  have hst : ∀ z ∈ halfDisk ρ, f z ∈ I.openStrip := fun z hz => (hm (halfDisk_mono hρ2.le hz)).1
  have hinj : InjOn (fun w => look I (f w)) (halfDisk ρ) := fun x hx y hy hxy => by
    refine hi (subset_closure (halfDisk_mono hρ2.le hx)) (subset_closure (halfDisk_mono hρ2.le hy)) ?_
    refine N79_1Pos.inj_near hI (S := f '' halfDisk ρ) (by rintro _ ⟨z, hz, rfl⟩; exact hst z hz) ?_ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hxy
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    have h1 := abs_lt.1 (him v (subset_closure hv)); have h2 := abs_lt.1 (him w (subset_closure hw))
    have h3 := Real.pi_gt_three
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨ρ, ⟨hρ0, hρ2⟩, him, hinj, fun u hu => ?_⟩
  have hsub := halfDisk_mono hu.2
  have hsub' := halfDisk_mono (hu.2.trans hρ2.le)
  have hdf : DifferentiableOn ℂ (fun w => look I (f w)) (halfDisk u) :=
    (map_facts hI).1.comp (hd.mono hsub') fun w hw => hst w (hsub hw)
  refine ⟨hu.1, hdf, hinj.mono hsub, fun w hw => (hm (hsub' hw)).2, fun x hx K hK hKc => ?_⟩
  -- the compact set, read on the ring
  have hR := ring_map hI
  obtain ⟨-, hinv⟩ := N79_1Cut.isOpen_image_and_inverse (ringW I).isOpen hR.1 hR.2.injOn
  have him' : localCoord I.map '' ((ringW I : Window) : Set ℂ) = points I.window := hR.2.image_eq
  rw [him'] at hinv
  have hKw : K ⊆ points I.window := hK.trans (off_le I L)
  set K' := Function.invFunOn (localCoord I.map) ((ringW I : Window) : Set ℂ) '' K with hK'
  have hKc' : IsCompact K' := hKc.image_of_continuousOn (hinv.continuousOn.mono hKw)
  have hKr : ∀ z ∈ K', z ∈ points (ringW I) ∧ localCoord I.map z ∈ K := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ∃ a ∈ ((ringW I : Window) : Set ℂ), localCoord I.map a = y := hR.2.surjOn (hKw hy)
    exact ⟨Function.invFunOn_mem h1, by rw [Function.invFunOn_eq h1]; exact hy⟩
  have hx' : x ∈ Icc (-r) r := ⟨by linarith [hx.1, hu.2], by linarith [hx.2, hu.2]⟩
  have hxK : toRing I (f (x : ℝ)) ∉ K' := fun h1 => by
    obtain ⟨h2, h3⟩ := hKr _ h1
    obtain ⟨t, ht, e1⟩ := hs x hx'
    have h4 := toRing_mem.1 h2
    rw [look_ring] at h3
    rw [e1] at h3 h4
    exact notMem_off hI ⟨ht.1.le, ht.2.le⟩ h4 (hK h3)
  have hcr : ContinuousWithinAt (fun w => toRing I (f w)) (halfDisk u) (x : ℂ) := by
    have h1 : Continuous (toRing I) := by unfold toRing; fun_prop
    exact h1.continuousAt.comp_continuousWithinAt ((hc _ (real_mem hr hx')).mono (hsub'.trans subset_closure))
  filter_upwards [hcr.eventually (hKc'.isClosed.isOpen_compl.mem_nhds hxK), self_mem_nhdsWithin] with w hw hwu hwK
  refine hw ⟨_, hwK, ?_⟩
  have h1 : toRing I (f w) ∈ ((ringW I : Window) : Set ℂ) := toRing_mem.2 (hst w (hsub hwu))
  exact hR.2.injOn.leftInvOn_invFunOn h1

/-- The true turn of the secants is unique. -/
theorem turn_unique {v : ℝ → ℂ} {S S' : ℝ → ℝ → ℝ} (h : liftedSecants (Ico 0 1) v S) (h' : liftedSecants (Ico 0 1) v S')
    (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, |S 0 t| ≤ π / 2) (h0' : ∀ t ∈ Ioo (0 : ℝ) 1, |S' 0 t| ≤ π / 2) {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    (hxy : x < y) : S x y = S' x y := by
  have hint : ∀ q ∈ secantDomain (Ico (0 : ℝ) 1), ∃ j : ℤ, Function.uncurry S q - Function.uncurry S' q = j * fullTurn := fun q hq =>
    N27_1Fin.argOf_diff (h.2 q hq) (h'.2 q hq)
  have hp : ((0 : ℝ), (1 / 2 : ℝ)) ∈ secantDomain (Ico (0 : ℝ) 1) :=
    ⟨⟨le_rfl, one_pos⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hc : IsPreconnected (secantDomain (Ico (0 : ℝ) 1)) := (N28_2Fin.convex_secant (convex_Ico _ _)).isPreconnected
  obtain ⟨j, hj⟩ := hint _ hp
  have h1 := N29_1.connected_turn_constant hc (h.1.sub h'.1) hint (x := (x, y)) ⟨hx, hy, hxy⟩ hp
  have b1 := abs_le.1 (h0 (1 / 2) ⟨by norm_num, by norm_num⟩)
  have b2 := abs_le.1 (h0' (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hj' : S 0 (1 / 2) - S' 0 (1 / 2) = j * fullTurn := hj
  have hpi := Real.pi_pos
  have h2 : j = 0 := Int.abs_lt_one_iff.1 (by
    have : |(j : ℝ)| < 1 := by
      unfold fullTurn at hj'
      rw [abs_lt]; constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]
    exact_mod_cast this)
  have h3 : S x y - S' x y = 0 := h1.trans (by show S 0 (1 / 2) - S' 0 (1 / 2) = 0; rw [hj', h2]; simp)
  linarith

end IGBlueprint.Lib.N79_1Rul.Lau

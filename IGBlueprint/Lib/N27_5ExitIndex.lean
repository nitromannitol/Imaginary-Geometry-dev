import IGBlueprint.Lib.N25_6MappedTerminalLaunch
import IGBlueprint.Lib.N25_6OpeningNoForce
import IGBlueprint.Lib.N25_6ProperReadMeas
import IGBlueprint.Lib.N27_1CommonDecoder
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N29_2BankWindow
import IGBlueprint.Lib.N27_5ExitNest
import IGBlueprint.Lib.N27_5SignalsDefs

/-! The countable family of openings and nests read on one fibre of the exit law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N27_5
open IGBlueprint IGBlueprint.Lib N37_3Mu N6_3Nest N20_0

/-- The two radii of the openings. -/
def exitRad (b : Bool) : ℝ := if b then 1/16 else 1/32

/-- The eight openings at the tip with exterior angles `U`, `V`. -/
def exitOpening (U V ρ : ℝ) (b : Bool × Bool × Bool) : Opening :=
  PlaneTurn.before (-U) (-V) ρ (if b.1 then I else -1 + I) (exitRad b.2.1)
    (if b.2.2 then -(7 * exitRad b.2.1 / 4) else 7 * exitRad b.2.1 / 4)

theorem exists_exit_bits {U V ρ : ℝ} (hw : (CircleWord.reciprocal (-U) (-V) ρ).legal) :
    ∃ b, (exitOpening U V ρ b).valid ∧ (exitOpening U V ρ b).unforced := by
  obtain ⟨z, hz, R, hR, x, hx, hv, hu, -⟩ := N29_2.exists_opening_with_fixed_interval hw
  have hz' : ∃ b : Bool, z = if b then I else -1 + I := by
    rcases hz with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have hR' : ∃ b : Bool, R = exitRad b := by
    rcases hR with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨b1, rfl⟩ := hz'
  obtain ⟨b2, rfl⟩ := hR'
  have hx' : ∃ b : Bool, x = if b then -(7 * exitRad b2 / 4) else 7 * exitRad b2 / 4 := by
    rcases hx with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨b3, rfl⟩ := hx'
  exact ⟨(b1, b2, b3), hv, hu⟩

/-- Choice of opening, chart domain and rational nest parameters. -/
abbrev ExitIdx := (Bool × Bool × Bool) × FamIndex × (ℚ × ℚ × ℕ × ℕ)

theorem isOpen_famDom : IsOpen famDom := isOpen_slitPlane.preimage (by fun_prop)

theorem exit_bare_heights (k : ℝ) {t : ℝ} (ht : t ≠ 0) :
    t ∉ Word.bare.marks ∧ Word.bare.heights k t = if t < 0 then -lam k else lam k := by
  have hL : IsEmpty (Fin Word.bare.left.length) := (inferInstance : IsEmpty (Fin 0))
  have hR : IsEmpty (Fin Word.bare.right.length) := (inferInstance : IsEmpty (Fin 0))
  constructor
  · unfold Word.marks InteractingSLE.forceJumpSet
    rw [Set.range_eq_empty, Set.range_eq_empty]
    simpa using ht
  · unfold Word.heights InteractingSLE.forceBoundaryData
    rw [Finset.univ_eq_empty, Finset.univ_eq_empty]
    simp [lam, InteractingSLE.sleLambda]

/-- The conditions under which the nest of index `(F, n)` is read through the opening `o`. -/
structure ExitHyp (k : ℝ) (o : Opening) (F : FamIndex) (n : ℚ × ℚ × ℕ × ℕ) (G : ℂ → ℂ)
    (V : Window) : Prop where
  valid : o.valid
  unforced : o.unforced
  ready : o.word.ready
  eps : 0 < (n.2.1 : ℝ) / n.2.2.1
  rho : 0 < (n.2.2.1 : ℝ)
  mid : |(n.1 : ℝ)| < (n.2.1 : ℝ) / n.2.2.1 * n.2.2.1
  diff : DifferentiableOn ℂ (famQ F) famDom
  cl : closure (points (famCap n).inside) ⊆ famDom
  inj : InjOn (famQ F) (closure (points (famCap n).inside))
  maps : MapsTo (famQ F) H H
  zero : famQ F 0 = 0
  real : ∀ t ∈ (famCap n).flat, (famQ F t).im = 0
  mono : StrictMonoOn (fun t : ℝ => (famQ F t).re) (famCap n).flat
  der : ∀ t ∈ (famCap n).flat, ∃ a : ℝ, 0 < a ∧ deriv (famQ F) t = (a : ℂ)
  lift : Lift H (famQ F) (famA F)
  arg0 : ∀ t ∈ (famCap n).flat, Tendsto (famA F) (𝓝[H] (t : ℂ)) (𝓝 0)
  avoid : ∀ z ∈ closure (points (famCap n).inside), famQ F z ≠ o.z
  inside : ∀ z ∈ closure (points (famCap n).inside), G (o.f (famQ F z)) ∈ points V
  marks : ∃ r : ℝ, 0 < r ∧ MapsTo (fun t : ℝ => (famQ F t).re) (famCap n).flat (Ioo (-r) r) ∧
    ∀ t ∈ Ioo (-r) r, t ≠ 0 →
      t ∉ o.word.marks ∧ o.word.heights k t = if t < 0 then -lam k else lam k

/-- The mapped nest of an admissible index. -/
theorem exit_nest {k : ℝ} {o : Opening} {F : FamIndex} {n : ℚ × ℚ × ℕ × ℕ} {G : ℂ → ℂ}
    {V : Window} (h : ExitHyp k o F n G V) :
    ∃ D : Nest, o.usable D ∧ o.model.valid D ∧
      (Launch.mk Word.bare id (fun _ => 0)).matchesOn D k o.model ∧
      points D.outer.inside = famQ F '' points (famCap n).inside ∧
      closure (points D.outer.inside) = famQ F '' closure (points (famCap n).inside) ∧
      onSphere D.middle.inside = (atInfinity (famQ F)) '' onSphere (pNest n).middle.inside ∧
      D.inner.edge.trace = (atInfinity (famQ F)) '' (pNest n).inner.edge.trace ∧
      MapsTo (G ∘ o.f) (closure (points D.outer.inside)) (points V) := by
  obtain ⟨r, hr, hS, hm⟩ := h.marks
  obtain ⟨D, B, hu, -, -, hin, -, he1, -, -, -, -, -, hcl, hpt, -, -, -⟩ :=
    N25_6.mapped_terminal_launch h.eps h.rho h.mid h.valid h.unforced N4_6.ready_bare (k := k)
      isOpen_famDom h.diff h.diff h.cl h.inj h.inj h.maps h.maps h.zero h.zero h.real h.real
      h.mono h.mono h.der h.avoid h.lift h.lift h.arg0 h.arg0 hr hr hS hS hm
      (fun t _ ht => exit_bare_heights k ht)
  have hcl' : closure (points D.outer.inside) = famQ F '' closure (points (famCap n).inside) :=
    hcl.symm
  refine ⟨D, hu, N27_1.model_valid hu.2.1 h.ready, ?_, hpt.symm, hcl', hin false, he1, ?_⟩
  · intro x hx
    have hD := hu.2.1.2.2.1
    have hxc : (x : ℂ) ∈ closure (points D.outer.inside) :=
      N4_1.cap_real_mem_closure hD (Ioo_subset_Icc_self hx)
    rw [hcl'] at hxc
    obtain ⟨w, hw, hwx⟩ := hxc
    have hv : (famCap n).valid :=
      (tNest_valid (k := (n.2.2.2 : ℝ)) h.eps h.rho h.mid).2.2.1
    have hwc : 0 < w.im ∨ w.im = 0 ∧ w.re ∈ (famCap n).flat := by
      refine N37_3Mu.closure_pt (B := famCap n) hv ?_
      exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hw)
    have hxr : x ∈ Ioo (-r) r := by
      rcases hwc with hw0 | ⟨hw0, hwf⟩
      · have h1 : 0 < (famQ F w).im := h.maps hw0
        rw [hwx] at h1
        simp at h1
      · have e : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hw0])
        have h1 := hS hwf
        change (famQ F (w.re : ℂ)).re ∈ Ioo (-r) r at h1
        rwa [← e, hwx, ofReal_re] at h1
    have hA : (Launch.mk Word.bare id (fun _ => 0)).wall x = x := rfl
    have hB : o.model.wall x = x := rfl
    refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, ?_⟩
    · rw [hA, hB]
      change x ∈ Word.bare.marks ↔ x ∈ o.word.marks
      by_cases hx0 : x = 0
      · subst hx0
        exact iff_of_true (mem_insert _ _) (mem_insert _ _)
      · exact iff_of_false (exit_bare_heights k hx0).1 (hm x hxr hx0).1
    · rw [hA, hB]
      intro hnm
      change x ∉ Word.bare.marks at hnm
      change Word.bare.heights k x = o.word.heights k x
      have hx0 : x ≠ 0 := fun h0 => hnm (h0 ▸ mem_insert _ _)
      rw [(exit_bare_heights k hx0).2, (hm x hxr hx0).2]
  · rw [hcl']
    rintro _ ⟨w, hw, rfl⟩
    exact h.inside w hw

/-- The chosen nest of an admissible index. -/
def exitNest {k : ℝ} {o : Opening} {F : FamIndex} {n : ℚ × ℚ × ℕ × ℕ} {G : ℂ → ℂ} {V : Window}
    (h : ExitHyp k o F n G V) : Nest :=
  (exit_nest h).choose

theorem exitNest_spec {k : ℝ} {o : Opening} {F : FamIndex} {n : ℚ × ℚ × ℕ × ℕ} {G : ℂ → ℂ}
    {V : Window} (h : ExitHyp k o F n G V) :
    o.usable (exitNest h) ∧ o.model.valid (exitNest h) ∧
      (Launch.mk Word.bare id (fun _ => 0)).matchesOn (exitNest h) k o.model ∧
      points (exitNest h).outer.inside = famQ F '' points (famCap n).inside ∧
      closure (points (exitNest h).outer.inside) =
        famQ F '' closure (points (famCap n).inside) ∧
      onSphere (exitNest h).middle.inside =
        (atInfinity (famQ F)) '' onSphere (pNest n).middle.inside ∧
      (exitNest h).inner.edge.trace = (atInfinity (famQ F)) '' (pNest n).inner.edge.trace ∧
      MapsTo (G ∘ o.f) (closure (points (exitNest h).outer.inside)) (points V) :=
  (exit_nest h).choose_spec

theorem exit_opening_zero {o : Opening} (hv : o.valid) : o.f 0 = cis o.a.w := by
  have h8 : 8 * o.R < o.z.im := hv.2.2.1
  have hR : 0 < o.R := hv.2.1
  have hz : o.z ≠ 0 := fun h => by
    rw [h, zero_im] at h8
    linarith
  have hz' : star o.z ≠ 0 := star_ne_zero.2 hz
  unfold Opening.f Opening.poleImage
  rw [zero_sub, zero_sub]
  field_simp

theorem exit_fibre_good {U V : Window} {e : PlaneRay} {c : ℝ} {L : Measure (ExitPair U)}
    (hGood : ∀ᵐ x ∂L, x.1 ∈ planeCont ∧ x.1.stoppedAt V ∧ c ≤ x.1.exitTime V ∧
      x.1.admissibleTo (x.1.exitTime V) ∧ x.1.absolute c = e)
    {o : Opening} (hv : o.valid) (hoa : o.a.w = -e.U c) :
    ∀ᵐ x ∂L, x.1 ∈ planeCont ∧ x.1.stoppedAt V ∧ c ≤ x.1.exitTime V ∧
      x.1.admissibleTo (x.1.exitTime V) ∧ x.1.absolute c = e ∧ cis (x.1.w c) = o.f 0 := by
  refine hGood.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, ?_⟩
  have hU : e.U c = x.1.U c := by
    rw [← hx.2.2.2.2]
    change x.1.U (min c c) = x.1.U c
    rw [min_self]
  rw [exit_opening_zero hv, hoa, hU]
  exact N29_1.cis_neg_fracTurn (x.1.U c)

/-- On a fibre over the absolute ray `e` at time `c`, every admissible index gives an almost
surely shining exit experiment. -/
theorem exit_fibre_shines {k : ℝ} {R : Test} (ho : OpenLight k R) {p : Seed} (hpk : p.q = k)
    {U V : Window} (hVU : V ≤ U) {e : PlaneRay} {c : ℝ}
    (he : reciprocalDisk (e.trace c) c (e.inv c))
    {L : Measure (ExitPair U)}
    (hGood : ∀ᵐ x ∂L, x.1 ∈ planeCont ∧ x.1.stoppedAt V ∧ c ≤ x.1.exitTime V ∧
      x.1.admissibleTo (x.1.exitTime V) ∧ x.1.absolute c = e)
    (htest : ∀ (o : Opening) (N : Nest), o.a = e.lifted p.ρ c → o.usable N → o.unforced →
      MapsTo (localCoord (e.inv c) ∘ o.f) (closure (points N.outer.inside)) (points V) →
      o.tested N k (L.map (o.fromExit N p c))) :
    ∀ᵐ x ∂L, ∀ (i : ExitIdx)
      (h : ExitHyp k (exitOpening (e.U c) (e.V c) p.ρ i.1) i.2.1 i.2.2 (localCoord (e.inv c)) V),
      Shines R ((exitOpening (e.U c) (e.V c) p.ρ i.1).fromExit (exitNest h) p c x) := by
  rw [ae_all_iff]
  intro i
  by_cases h : ExitHyp k (exitOpening (e.U c) (e.V c) p.ρ i.1) i.2.1 i.2.2 (localCoord (e.inv c)) V
  swap
  · exact ae_of_all _ fun x h' => absurd h' h
  obtain ⟨hu, hmv, hm, -, -, -, -, hfit⟩ := exitNest_spec h
  set o := exitOpening (e.U c) (e.V c) p.ρ i.1 with hodef
  have hoa : o.a = e.lifted p.ρ c := rfl
  have ht := htest o (exitNest h) hoa hu h.unforced hfit
  have hgood := exit_fibre_good (U := U) (V := V) hGood h.valid
    (o := o) (show o.a.w = -e.U c from rfl)
  have hmeas := N25_6.aemeasurable_fromExit_fixed hVU he hu p hfit hgood
  have hs := ae_of_ae_map hmeas (ho (exitNest h) o hu.2.1 hmv hm _ ht)
  exact hs.mono fun x hx _ => hx

end IGBlueprint.Lib.N27_5

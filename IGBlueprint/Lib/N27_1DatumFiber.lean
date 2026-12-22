import IGBlueprint.Lib.N27_1CodeJoint
import IGBlueprint.Lib.N27_1CoverFiber
import IGBlueprint.Lib.N27_1TurnRead
import IGBlueprint.Lib.N27_1JoinPrefix
import IGBlueprint.Lib.N27_1PrefixPath
import IGBlueprint.Lib.N27_1Lands
import IGBlueprint.Lib.N27_1CapChart

/-! Node 27.1 (board draft, igc-c2): **ray-side pointwise fibre uniqueness of the cap step.**

This is the deterministic input to the ray side of `h1s`. Once the ray sample space is standard
Borel (CandidateRep), it goes to `N22_1.recovers_of_conull_fiber_unique`.

* `Same x x'`: two stop data agree in everything the cap step reads. That is regularity, the
  driver and separator at the stop, and the prefix read.
* `Same` gives equal openings, word-set and far-set memberships, selection memberships and first
  selection index. The map-back codes agree too, because their spec reads only the opening and
  the prefix hull. So the next state agrees: `step_eq`.
* `same_of_chainState`: equal chain states (and equal turn, `index 0`) give `Same` at the
  current stop, by `JoinPrefix.chainState_eq_prefixTo`, `PrefixPath.eq_of_prefixTo`, `TurnRead`
  and `StoppedRead`.

So on the ray side the next cap-chain state is a function of (field, state, turn) at regular
data. The word sets are taken maximal, `G i = wordSet ∩ farSet`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace DatumFiber

/-- Two stop data agree in everything the cap step reads. -/
structure Same (x x' : ℝ × PlaneRay) : Prop where
  cont : x.2 ∈ N20_0.planeCont
  cont' : x'.2 ∈ N20_0.planeCont
  U : x.2.U x.1 = x'.2.U x'.1
  X : x.2.X x.1 = x'.2.X x'.1
  read : N22_1.prefixRead x = N22_1.prefixRead x'

variable {x x' : ℝ × PlaneRay}

theorem opening_eq (h : Same x x') {ρ : ℝ} (T : CapOpening.Template) :
    CapOpening.opening ρ T x = CapOpening.opening ρ T x' :=
  CoverFiber.opening_congr h.cont h.cont' h.U h.X

theorem angle_eq (h : Same x x') : CoverWords.angle x = CoverWords.angle x' := by
  unfold CoverWords.angle
  rw [show N20_0.planeContinuous x.2 = x.2 from if_pos h.cont,
    show N20_0.planeContinuous x'.2 = x'.2 from if_pos h.cont']
  exact h.X

theorem mem_wordSet_iff (h : Same x x') (T : CapOpening.Template) :
    x ∈ CoverWords.wordSet T ↔ x' ∈ CoverWords.wordSet T := by
  have hc : x.2 ∈ N20_0.planeCont ↔ x'.2 ∈ N20_0.planeCont := iff_of_true h.cont h.cont'
  simp only [CoverWords.wordSet, mem_setOf_eq, angle_eq h, hc]

theorem mem_farSet_iff (h : Same x x') (N : Nest) (T : CapOpening.Template) :
    x ∈ CapChainBare.farSet N T ↔ x' ∈ CapChainBare.farSet N T := by
  simp only [CapChainBare.farSet, mem_setOf_eq, angle_eq h]

theorem mem_sel_iff (h : Same x x') {cv : CapSelect.Cover} {N : Nest}
    (hG : ∀ i, cv.G i = CoverWords.wordSet (cv.T i) ∩ CapChainBare.farSet N (cv.T i))
    (Gc : Curve × ℂ → Sph) (ρ : ℝ) (i : ℕ) :
    x ∈ cv.sel Gc ρ i ↔ x' ∈ cv.sel Gc ρ i := by
  refine CoverFiber.mem_sel_congr h.read (opening_eq h _) (iff_of_true h.cont h.cont') ?_
  rw [hG i]
  exact and_congr (mem_wordSet_iff h _) (mem_farSet_iff h _ _)

theorem firstIdx_eq (h : Same x x') {cv : CapSelect.Cover} {N : Nest}
    (hG : ∀ i, cv.G i = CoverWords.wordSet (cv.T i) ∩ CapChainBare.farSet N (cv.T i))
    (Gc : Curve × ℂ → Sph) (ρ : ℝ) :
    CoverFiber.firstIdx (cv.sel Gc ρ) x = CoverFiber.firstIdx (cv.sel Gc ρ) x' :=
  CoverFiber.firstIdx_congr fun i => mem_sel_iff h hG Gc ρ i

/-- **The cap step at two stop data that agree.** With the first selection index, the decoded
next state at the same field and the same valid prefix is the same. -/
theorem step_eq {cv : CapSelect.Cover} {N : Nest} {Gc : Curve × ℂ → Sph} {ρ : ℝ} {p : Seed}
    {U : Window}
    (hG : ∀ i, cv.G i = CoverWords.wordSet (cv.T i) ∩ CapChainBare.farSet N (cv.T i))
    {Gb : Fld N.middle.inside → Curve}
    {Fi : (i : ℕ) → (ℝ × PlaneRay) × Curve →
      C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph)}
    (hFi : ∀ i (θ : ℝ × PlaneRay) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
      c.trace = pt '' e.trace s → c.run 0 = pt 0 →
      ∀ y : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
        Fi i (θ, c) y = e.inv s (pt ((CapOpening.opening ρ (cv.T i) θ).f (value (y : Sph)))))
    (h : Same x x') {e : PlaneRay} (hg : e.generated) {s : ℝ} {c : Curve}
    (hc : c.trace = pt '' e.trace s) (h0 : c.run 0 = pt 0) (f : Fld U) :
    capStepDecoder (U := U)
        (CapRead.capChart Gc (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x)) x))
        (CapRead.capTerm Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x)) x) N p) Gb
        (fun c => Fi (CoverFiber.firstIdx (cv.sel Gc ρ) x) (x, c)) (f, c) =
      capStepDecoder (U := U)
        (CapRead.capChart Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x'))
        (CapRead.capTerm Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x') N p) Gb
        (fun c => Fi (CoverFiber.firstIdx (cv.sel Gc ρ) x') (x', c)) (f, c) := by
  have ho : ∀ T, CapOpening.opening ρ T x = CapOpening.opening ρ T x' := fun T => opening_eq h T
  have hF : ∀ i, Fi i (x, c) = Fi i (x', c) := fun i => by
    ext y
    rw [hFi i x e hg s c hc h0 y, hFi i x' e hg s c hc h0 y, ho]
  rw [firstIdx_eq h hG Gc ρ]
  simp only [capStepDecoder, ho, hF]

/-- **Equal chain states give agreeing stop data.** For two generated, prefix-regular rays with
the same turn (`index 0`), strictly increasing stops with tips off `0`, and canonical regular data
at the `n`-th stop, equal `n`-th chain states give `Same` at the `n`-th stop. -/
theorem same_of_chainState {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (he : e ∈ N22_1.PrefixRegular) (he' : e' ∈ N22_1.PrefixRegular) (hi : e.index 0 = e'.index 0)
    {σ σ' : ℕ → ℝ} (hσ : ∀ n, σ n < σ (n + 1)) (hσ' : ∀ n, σ' n < σ' (n + 1))
    (hη0 : ∀ n, e.η (σ n) ≠ 0) (hη0' : ∀ n, e'.η (σ' n) ≠ 0) {n : ℕ}
    (hs0 : 0 ≤ σ n) (hce : e.canonicalTo (σ n)) (hce' : e'.canonicalTo (σ' n))
    (hUc : Continuous e.U) (hUc' : Continuous e'.U) (hXc : Continuous e.X)
    (hXc' : Continuous e'.X) (hx : e.absolute (σ n) ∈ N20_0.planeCont)
    (hx' : e'.absolute (σ' n) ∈ N20_0.planeCont)
    (h : CapStepState.chainState e σ n = CapStepState.chainState e' σ' n) :
    Same (σ n, e.absolute (σ n)) (σ' n, e'.absolute (σ' n)) := by
  rw [JoinPrefix.chainState_eq_prefixTo hg hσ hη0 n,
    JoinPrefix.chainState_eq_prefixTo hg' hσ' hη0' n] at h
  obtain ⟨hss, hEq⟩ := PrefixPath.eq_of_prefixTo hg hg' he he' h
  have hce'' : e'.canonicalTo (σ n) := by rw [hss]; exact hce'
  refine ⟨hx, hx', ?_, ?_, ?_⟩
  · show (e.absolute (σ n)).U (σ n) = (e'.absolute (σ' n)).U (σ' n)
    rw [← hss, StopAgree.absolute_U_of_le le_rfl, StopAgree.absolute_U_of_le le_rfl]
    exact TurnRead.U_eq_of_prefix_index hg hg' hs0 hEq hi (mem_Iic.2 le_rfl)
  · show (e.absolute (σ n)).X (σ n) = (e'.absolute (σ' n)).X (σ' n)
    rw [← hss, StopAgree.absolute_X_of_le le_rfl, StopAgree.absolute_X_of_le le_rfl]
    exact StoppedRead.X_eq_of_prefix_canonical hce hce'' hUc hUc' hXc hXc' hEq
      (mem_Iic.2 le_rfl)
  · show N22_1.prefixRead (σ n, e.absolute (σ n)) = N22_1.prefixRead (σ' n, e'.absolute (σ' n))
    rw [N22_1.prefixRead_eq (absolute_mem_prefixRegular he _),
      N22_1.prefixRead_eq (absolute_mem_prefixRegular he' _),
      StopAgree.prefixTo_absolute le_rfl, StopAgree.prefixTo_absolute le_rfl]
    exact h

/-- **The cap step reads the field only through the observed corridor coordinate.** If the step
chart at the prefix is the corridor chart after a map `G` of the step window into the observation
window, then equal observed coordinate fields give equal next states (`cap_field_factor`). -/
theorem step_eq_of_obs {U W : Window} {K : Set Sph} {C : Corridor} (hfits : C.fits U) (σ : ℝ)
    {E : Curve → ℂ → ℂ} {g : Curve → ℂ → ℝ} {D : Fld W → Curve} {F : Curve → C(K, Sph)}
    {c : Curve} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (points W)) (hGi : InjOn G (points W))
    (hGm : MapsTo G (points W) (points C.obs)) (hgc : ContinuousOn (g c) (points W))
    (hE : EqOn (E c) (C.f ∘ G) (points W)) {h h' : Fld U}
    (hobs : coordField C.obs C.f C.a σ h = coordField C.obs C.f C.a σ h') :
    capStepDecoder E g D F (h, c) = capStepDecoder E g D F (h', c) := by
  show N1_1J.joinC (c, Curve.ofRaw (N4_6RandomMap.rawImage (F c) (D (pullAdd W (E c) (g c) h)))) =
    N1_1J.joinC (c, Curve.ofRaw (N4_6RandomMap.rawImage (F c) (D (pullAdd W (E c) (g c) h'))))
  rw [cap_field_factor hfits σ hG hGi hGm hgc hE h, cap_field_factor hfits σ hG hGi hGm hgc hE h',
    hobs]

/-- **The next cap state is a function of (observed field, agreeing stop datum, prefix).**
`step_eq` followed by `step_eq_of_obs`, when the step chart at the second datum is the corridor
chart after a map `Gm` of the middle cap into the observation window. -/
theorem next_eq {cv : CapSelect.Cover} {N : Nest} {Gc : Curve × ℂ → Sph} {ρ : ℝ} {p : Seed}
    {U : Window} {C : Corridor} (hfits : C.fits U) (σ : ℝ)
    (hG : ∀ i, cv.G i = CoverWords.wordSet (cv.T i) ∩ CapChainBare.farSet N (cv.T i))
    {Gb : Fld N.middle.inside → Curve}
    {Fi : (i : ℕ) → (ℝ × PlaneRay) × Curve →
      C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph)}
    (hFi : ∀ i (θ : ℝ × PlaneRay) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
      c.trace = pt '' e.trace s → c.run 0 = pt 0 →
      ∀ y : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
        Fi i (θ, c) y = e.inv s (pt ((CapOpening.opening ρ (cv.T i) θ).f (value (y : Sph)))))
    (h : Same x x') {e : PlaneRay} (hg : e.generated) {s : ℝ} {c : Curve}
    (hc : c.trace = pt '' e.trace s) (h0 : c.run 0 = pt 0) {Gm : ℂ → ℂ}
    (hGd : DifferentiableOn ℂ Gm (points N.middle.inside))
    (hGi : InjOn Gm (points N.middle.inside))
    (hGm : MapsTo Gm (points N.middle.inside) (points C.obs))
    (hgc : ContinuousOn (CapRead.capTerm Gc
      (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x') N p c)
      (points N.middle.inside))
    (hE : EqOn (CapRead.capChart Gc
      (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x') c)
      (C.f ∘ Gm) (points N.middle.inside))
    {f f' : Fld U} (hobs : coordField C.obs C.f C.a σ f = coordField C.obs C.f C.a σ f') :
    capStepDecoder (U := U)
        (CapRead.capChart Gc (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x)) x))
        (CapRead.capTerm Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x)) x) N p) Gb
        (fun c => Fi (CoverFiber.firstIdx (cv.sel Gc ρ) x) (x, c)) (f, c) =
      capStepDecoder (U := U)
        (CapRead.capChart Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x'))
        (CapRead.capTerm Gc
          (CapOpening.opening ρ (cv.T (CoverFiber.firstIdx (cv.sel Gc ρ) x')) x') N p) Gb
        (fun c => Fi (CoverFiber.firstIdx (cv.sel Gc ρ) x') (x', c)) (f', c) :=
  (step_eq (Gc := Gc) (p := p) hG hFi h hg hc h0 f).trans
    (step_eq_of_obs hfits σ hGd hGi hGm hgc hE hobs)

end DatumFiber

end IGBlueprint.Lib.N27_1

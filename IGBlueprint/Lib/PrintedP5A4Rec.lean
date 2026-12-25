import IGBlueprint.Lib.PrintedP5A4Local
import IGBlueprint.Lib.PrintedP5A4Turn
import IGBlueprint.Lib.N27_3FinPairDef
import IGBlueprint.Lib.N27_1StoppedRead

/-!
# IG IV, Theorem 1.7: the record of a stopped ray does not depend on the window it is read in

The record of the ray up to the stop is the pair of the stop and the stopped ray with its turn number. To see that it
depends only on the field near the curve, the ray is read up to the exit from a small window round the curve, with the
turn number fixed by the field on an annulus. This file has the deterministic part (`rd_exit`), the choice of the turn
(`normAt`), the statement that all windows read the same turn (`plane_reads`), the windows (`exists_balls`), and the
statement that two good fields give the same stopped ray (`nice_absolute_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N27_3Fin (Rcd rcdAt)

/-! ### The stop, read from the ray up to another exit -/

/-- A ray which leaves a window is outside it at its exit time, and inside before. -/
theorem exit_att {e : PlaneRay} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0)) {V : Window}
    (hV : (0 : ℂ) ∈ points V) (he : ∃ s, e.η s ∉ points V) :
    e.η (e.exitTime V) ∉ points V ∧ ∀ s < e.exitTime V, e.η s ∈ points V := by
  have hS : IsClosed {s | e.η s ∉ points V} := V.isOpen.isClosed_compl.preimage hc
  have hb : BddBelow {s | e.η s ∉ points V} := by
    obtain ⟨a, ha⟩ := eventually_atBot.1 (h0.eventually (V.isOpen.mem_nhds hV))
    exact ⟨a, fun s hs => le_of_not_gt fun h => hs (ha s h.le)⟩
  refine ⟨hS.csInf_mem he hb, fun s hs => ?_⟩
  by_contra h
  exact absurd (csInf_le hb h) (not_le.2 hs)

theorem absolute_absolute_le (e : PlaneRay) {T E : ℝ} (h : T ≤ E) : (e.absolute E).absolute T = e.absolute T := by
  have m : (min E ∘ min T : ℝ → ℝ) = min T := funext fun s => min_eq_right ((min_le_left _ _).trans h)
  show (⟨e.U ∘ (min E ∘ min T), e.X ∘ (min E ∘ min T), e.η ∘ (min E ∘ min T)⟩ : PlaneRay) =
    ⟨e.U ∘ min T, e.X ∘ min T, e.η ∘ min T⟩
  rw [m]

open Classical in
/-- The record of the stop `o` or the exit from `D`, computed from a ray which may be stopped already. -/
def rd (o : Option ℝ) (D : Window) (e : PlaneRay) : Rcd :=
  rcdAt (fun e => if ∃ s, e.η s ∉ points D then N30_2Fin.stp o D e else o.getD 0) e

/-- **The record is read from the ray up to the exit from any window which holds the stopped path.** -/
theorem rd_exit {o : Option ℝ} {D W : Window} {e : PlaneRay} (hc : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (hD0 : (0 : ℂ) ∈ points D) (hW0 : (0 : ℂ) ∈ points W) (hD : ∃ s, e.η s ∉ points D)
    (hW : ∃ s, e.η s ∉ points W) (hin : ∀ s ≤ N30_2Fin.stp o D e, e.η s ∈ points W) :
    rd o D (e.exitRay W) = rcdAt (N30_2Fin.stp o D) e := by
  obtain ⟨-, hDl⟩ := exit_att hc h0 hD0 hD
  obtain ⟨hDn, -⟩ := exit_att hc h0 hD0 hD
  obtain ⟨hWn, -⟩ := exit_att hc h0 hW0 hW
  have hTE : N30_2Fin.stp o D e < e.exitTime W := lt_of_not_ge fun h => hWn (hin _ h)
  have hη : ∀ s, (e.exitRay W).η s = e.η (min (e.exitTime W) s) := fun _ => rfl
  have key : rd o D (e.exitRay W) =
      (N30_2Fin.stp o D e, (e.exitRay W).absolute (N30_2Fin.stp o D e)) := by
    by_cases hle : e.exitTime D ≤ e.exitTime W
    · have h1 : (e.exitRay W).η (e.exitTime D) ∉ points D := by rw [hη, min_eq_right hle]; exact hDn
      have h2 : (e.exitRay W).exitTime D = e.exitTime D := by
        refine IsLeast.csInf_eq ⟨h1, fun s hs => le_of_not_gt fun h => hs ?_⟩
        rw [hη, min_eq_right (h.le.trans hle)]
        exact hDl s h
      have h3 : N30_2Fin.stp o D (e.exitRay W) = N30_2Fin.stp o D e := by
        cases o
        · exact h2
        · exact congrArg (min _) h2
      have h4 : ∃ s, (e.exitRay W).η s ∉ points D := ⟨_, h1⟩
      unfold rd rcdAt
      simp only [if_pos h4, h3]
    · have hlt := not_le.1 hle
      have h3 : ¬ ∃ s, (e.exitRay W).η s ∉ points D := by
        rintro ⟨s, hs⟩
        rw [hη] at hs
        exact hs (hDl _ ((min_le_left _ _).trans_lt hlt))
      have h4 : o.getD 0 = N30_2Fin.stp o D e := by
        cases o with
        | none => exact absurd (hTE.trans hlt) (lt_irrefl (e.exitTime D))
        | some q =>
          have h5 : min q (e.exitTime D) < e.exitTime W := hTE
          have h6 : q < e.exitTime W := by
            rcases min_lt_iff.1 h5 with h | h
            · exact h
            · exact absurd (h.trans hlt) (lt_irrefl _)
          exact (min_eq_left (h6.trans hlt).le).symm
      unfold rd rcdAt
      simp only [if_neg h3, h4]
  rw [key]
  exact Prod.ext rfl (absolute_absolute_le e hTE.le)

/-! ### The turn fixed by the field -/

/-- The field, shifted by a multiple of `r` so that its value at `ψ` lies in `[0, r)`. -/
def normAt (r : ℝ) {U : Window} (ψ : Test U) (χ : Fld U) : Fld U := shift χ (-(⌊χ ψ / r⌋ : ℝ) * r)

theorem measurable_normAt (r : ℝ) {U : Window} (ψ : Test U) : Measurable (normAt r ψ) := by
  have h : Measurable fun χ : Fld U => -(⌊χ ψ / r⌋ : ℝ) * r :=
    (((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp ((N25_2.measurable_eval ψ).div_const r))).neg).mul_const r
  exact N25_2.measurable_shiftMap.comp (measurable_id.prodMk h)

theorem normAt_eq_shift (r : ℝ) {U : Window} (ψ : Test U) (χ : Fld U) :
    ∃ n : ℤ, normAt r ψ χ = shift χ (n * r) :=
  ⟨-⌊χ ψ / r⌋, by unfold normAt; push_cast; rfl⟩

/-- On a window which holds the test, the normalised fields of two fields which agree up to turns are equal. -/
theorem normAt_local {r : ℝ} (hr : r ≠ 0) {M U : Window} (hM : M ≤ U) (ψ : Test M) (hψ : mass ψ = 1)
    {χ χ' : Fld U} (h : fieldCongr r (restrictField M χ) (restrictField M χ')) :
    restrictField M (normAt r (asTest U ψ) χ) = restrictField M (normAt r (asTest U ψ) χ') := by
  obtain ⟨j, hj⟩ := h
  have hv : χ' (asTest U ψ) = χ (asTest U ψ) + j * r := by
    have := congrArg (fun k : Fld M => k ψ) hj
    simp only [N25_2Pin.shift_apply, N2_3R.restrictField_apply hM] at this
    rw [this, hψ, mul_one]
  have hfl : ⌊χ' (asTest U ψ) / r⌋ = ⌊χ (asTest U ψ) / r⌋ + j := by
    rw [hv, add_div, mul_div_cancel_right₀ _ hr, Int.floor_add_intCast]
  unfold normAt
  rw [N29_12Fin.restrict_shift hM, N29_12Fin.restrict_shift hM, hj, N25_2Pin.shift_shift, hfl]
  congr 1
  push_cast
  ring

/-! ### All windows read the same turn -/

/-- **One turn for countably many readings.** -/
theorem plane_reads {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) {F : WPField (sd k).r → PlaneRay}
    (hF : PlaneVersion (sd k) F) (z : ℂ) (θ : ℝ) {ι : Type} [Countable ι] (V O : ι → Window)
    (h0 : ∀ s, (0 : ℂ) ∈ points (V s)) (hV : ∀ s, IsCompact (closure (points (V s))))
    (T : ∀ s, Fld (O s) → PlaneRay)
    (hT : ∀ s (b : Background) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → Fld b.U) (γ : Ω → Ray),
      b.fits (sd k) → RaySample b (sd k) P z θ h γ → O s ≤ b.U →
      ∀ᵐ x ∂P, T s (restrictField (O s) (h x)) = Ray.stop (around b.U z) (V s) (γ x)) :
    ∀ᵐ g ∂plaw (sd k), ∃ i : ℤ, ∀ s,
      T s (restrictField (O s) g) = ((F (nf (sd k).r z (θ * (sd k).σ) g)).addIndex i).exitRay (V s) := by
  have hp : (sd k).good := N28_4Fin.good hk
  have hr : 0 < (sd k).r := N21_2.seed_r_pos hp
  obtain ⟨S, -, hsample, halign⟩ := N28_4Fin.exists_sample hp hF z θ
  have hfits : (Background.plane (sd k).r).fits (sd k) := by
    refine ⟨Or.inr ⟨rfl, rfl, hr⟩, ?_, fun _ => rfl⟩
    exact (isConnected_univ : IsConnected (univ : Set ℂ))
  have hrd : ∀ᵐ g ∂plaw (sd k), N29_12Fin.Rd hk hG F θ z g := N29_12Fin.ae_rd hk hG hF θ z
  have hal : ∀ᵐ g ∂plaw (sd k), ∃ i : ℤ, S g = ((F (nf (sd k).r z (θ * (sd k).σ) g)).addIndex i).sequence := by
    have hs := hsample.2.2
    simp only [show (Background.plane (sd k).r).U = ⊤ from rfl, ite_true] at hs
    obtain ⟨e, he, hal⟩ := hs
    have h1 : ∀ᵐ g ∂plaw (sd k), F (nf (sd k).r z (θ * (sd k).σ) g) = e g :=
      ae_of_ae_map (p := fun y : PlanePair (sd k) => F y.2 = y.1) he.1 (by rw [he.2]; exact hF.2)
    filter_upwards [h1, hal, halign] with g h2 ⟨i, hi⟩ ha
    exact ⟨i, ha i (by rw [h2]; exact hi.1)⟩
  have hall : ∀ᵐ g ∂plaw (sd k), ∀ s, T s (restrictField (O s) g) = Ray.stop (around ⊤ z) (V s) (S g) :=
    ae_all_iff.2 fun s => hT s (.plane (sd k).r) PlaneField (plaw (sd k)) id S hfits hsample le_top
  filter_upwards [hrd, hal, hall] with g hg ⟨i, hi⟩ hs
  refine ⟨i, fun s => ?_⟩
  have h1 := N25_1Fin.stop_plane (W := V s) (e := F (nf (sd k).r z (θ * (sd k).σ) g)) hg.nice.full i 0 (h0 s) (hV s)
  have h2 : ∀ a : PlaneRay, a.addIndex 0 = a := fun a => by
    cases a
    simp [PlaneRay.addIndex]
  rw [h2, add_zero] at h1
  rw [hs s, hi, show around (⊤ : Window) z = ⊤ from if_pos rfl, h1]
  rfl

/-! ### The windows -/

/-- A compact connected set in an open set lies in a connected union of rational disks whose doubles stay in it. -/
theorem exists_balls {K W : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ s : Finset ((ℚ × ℚ) × ℚ), (∀ x ∈ s, (0 : ℝ) < x.2) ∧ (K ⊆ ⋃ x ∈ s, ball (ratC x.1) x.2) ∧
      IsConnected (⋃ x ∈ s, ball (ratC x.1) x.2) ∧ (⋃ x ∈ s, ball (ratC x.1) (2 * x.2)) ⊆ W := by
  classical
  have hb : ∀ p ∈ K, ∃ x : (ℚ × ℚ) × ℚ, (0 : ℝ) < x.2 ∧ p ∈ ball (ratC x.1) x.2 ∧ ball (ratC x.1) (2 * x.2) ⊆ W := by
    intro p hp
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hW p (hKW hp)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 8 < ε / 4 by linarith)
    have hr : (0 : ℝ) < r := by linarith
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show p.re - r / 2 < p.re by linarith)
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show p.im - r / 2 < p.im by linarith)
    have hd : dist p (ratC (a, c)) < r := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |(p - ratC (a, c)).re| < r / 2 := by
        show |p.re - (a : ℝ)| < r / 2
        rw [abs_lt]; constructor <;> linarith
      have h2 : |(p - ratC (a, c)).im| < r / 2 := by
        show |p.im - (c : ℝ)| < r / 2
        rw [abs_lt]; constructor <;> linarith
      linarith
    refine ⟨((a, c), r), hr, mem_ball.2 hd, fun y hy => hsub (mem_ball.2 ?_)⟩
    have h1 := dist_triangle y (ratC (a, c)) p
    rw [mem_ball] at hy
    rw [dist_comm (ratC (a, c)) p] at h1
    dsimp only at hy
    linarith
  choose! f hf0 hfm hfW using hb
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun p => ball (ratC (f p).1) (f p).2)
    fun p hp => isOpen_ball.mem_nhds (hfm p hp)
  set s := t.image f with hs
  have hmem : ∀ x ∈ s, ∃ p ∈ t, f p = x := fun x hx => Finset.mem_image.1 hx
  have hsub : K ⊆ ⋃ x ∈ s, ball (ratC x.1) x.2 := fun p hp => by
    obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hcov hp)
    exact mem_iUnion₂.2 ⟨f y, Finset.mem_image_of_mem f hy, hpy⟩
  refine ⟨s, fun x hx => ?_, hsub, ?_, iUnion₂_subset fun x hx => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hmem x hx
    exact hf0 p (htK p hp)
  · obtain ⟨z, hz⟩ := hKc.nonempty
    have e : (⋃ x ∈ s, ball (ratC x.1) x.2) =
        ⋃₀ ((fun x : (ℚ × ℚ) × ℚ => K ∪ ball (ratC x.1) x.2) '' (s : Set ((ℚ × ℚ) × ℚ))) := by
      rw [sUnion_image]
      apply Subset.antisymm
      · exact iUnion₂_mono fun x _ => subset_union_right
      · refine iUnion₂_subset fun x hx => union_subset hsub ?_
        exact subset_biUnion_of_mem (u := fun x : (ℚ × ℚ) × ℚ => ball (ratC x.1) x.2) hx
    refine ⟨⟨z, hsub hz⟩, ?_⟩
    rw [e]
    refine isPreconnected_sUnion z _ ?_ ?_
    · rintro _ ⟨x, -, rfl⟩
      exact Or.inl hz
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hmem x hx
      have hpK := htK p hp
      refine IsPreconnected.union p hpK (hfm p hpK) hKc.isPreconnected ?_
      exact (convex_ball _ _).isPreconnected
  · obtain ⟨p, hp, rfl⟩ := hmem x hx
    exact hfW p (htK p hp)

/-! ### Two good fields -/

/-- **The stopped ray is a function of its path**, up to whole turns. -/
theorem nice_absolute_eq {e e' : PlaneRay} (h : N28_4Fin.Nice e) (h' : N28_4Fin.Nice e') {T : ℝ}
    (hη : EqOn e.η e'.η (Iic T)) :
    ∃ n : ℤ, e.absolute T = (e'.addIndex n).absolute T := by
  have c := h.full.can
  have c' := h'.full.can
  have hU : ∀ a : PlaneRay, a.canonical → Continuous a.U := fun a ha =>
    N24_5.continuous_U_of_generated fun t => (ha.2 t).1
  have hX : ∀ a : PlaneRay, a.canonical → Continuous a.X := fun a ha =>
    N27_1.ForceBarrier.continuous_X_of_admissible ⟨ha.1, fun t => ⟨(ha.2 t).1, (ha.2 t).2.1⟩⟩
  obtain ⟨n, hn⟩ := N27_1.StoppedRead.U_shift_of_prefix_to (c.2 T).1 (c'.2 T).1 hη
  have hXe := N27_1.StoppedRead.X_eq_of_prefix_canonical (c.2 T) (c'.2 T) (hU e c) (hU e' c') (hX e c) (hX e' c') hη
  refine ⟨n, ?_⟩
  show (⟨e.U ∘ min T, e.X ∘ min T, e.η ∘ min T⟩ : PlaneRay) =
    ⟨(fun s => e'.U s + n * fullTurn) ∘ min T, e'.X ∘ min T, e'.η ∘ min T⟩
  congr 1
  · exact funext fun s => hn _ (min_le_left _ _)
  · exact funext fun s => hXe (mem_Iic.2 (min_le_left _ _))
  · exact funext fun s => hη (mem_Iic.2 (min_le_left _ _))

end IGBlueprint.PrintedP5

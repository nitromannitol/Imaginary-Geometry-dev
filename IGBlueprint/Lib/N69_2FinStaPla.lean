import IGBlueprint.Lib.N69_1FinBnk
import IGBlueprint.Lib.N69_4FinSid
import IGBlueprint.Lib.N69_2FinStaFld

/-!
# Node 69.2, `StartStep`: the two banks up to the landing are the walls of the plane

`wide_ae`: the version of `N69_1Fin.near2` for compact sets instead of a neighbourhood of the target. **`wall_ae`**: for each `n` the two banks, up to a point which is not over the
compact set `Qs u n`, run along the two walls of a plane field, which agrees over `Qs u n` with the outward field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd nf plaw pos Nice ray Germ)
open IGBlueprint.Lib.N36_2Fin (ae_codeO codeO_congr exit_trk)
open IGBlueprint.Lib.N43_1Fin (codeO Pair ratW ratW_basis RatIx Trk)
open IGBlueprint.Lib.N64_3Fin (Good)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N69_1Fin (nf_shift lo up ryO trn ctr ctr_mem lg prj_eq dk0 dkk walls_sht)
open IGBlueprint.Lib.N69_4Fin (Lgc Sht lgc_of pre_trans zero_of Qs qs_compact qs_convex qs_ctr qs_sub)

variable {k α : ℝ} {b : Steps} {z : ℂ} {h : HField}

/-- **A ray of the half-plane starts along the ray `e` of the plane**, up to a point outside `Q`. -/
def GoesTo (k α : ℝ) (b : Steps) (z : ℂ) (h : HField) (Q : Set ℂ) (e : PlaneRay) : Prop :=
  ∃ E : ℝ, ∃ x : Trk (pos e z) z E, (∀ r < E, pos e z r ∈ H) ∧ pos e z E ∉ Q ∧ x.crv.Prefix (halfPath k α b z h)

theorem goTo_of (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (hG : Good k α b z h) {l : RatIx (points hWin)} (hl : z ∈ points (ratW (points hWin) l).1)
    {Q : Set ℂ} (hQ : Q ⊆ points (ratW (points hWin) l).1) {e : PlaneRay} (he : Nice e)
    (H1 : codeO (sd k) z (α * (sd k).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 h) =
      N36_2Fin.stp e (ratW (points hWin) l).1 z) : GoesTo k α b z h Q e := by
  obtain ⟨T, hT, -, -, x, e1⟩ := hG.1.2 l hl
  have hp := (ratW_basis (points hWin)).pair l
  obtain ⟨T', b1, b2, x', e2⟩ := exit_trk he hl hp.ins.1
  have H2 : x'.crv = x.crv := (e1.symm.trans (H1.trans e2)).symm
  refine ⟨T', x', fun r hr => hp.sub (subset_closure (subset_closure.trans hp.ins.2 (b1 r hr))), fun hq => b2 (hQ hq), ?_⟩
  rw [H2]; exact N57_2Fin.crv_prefix hk hb hz hG hT x

/-- **Fields and rays over compact sets.** -/
theorem wide_ae (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {Good' : WPField (sd k).r → Prop} (hG : ∀ᵐ x ∂wpField (sd k).r, Good' x)
    {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) {A : Set ℝ} (hA : A.Countable) (c : ℝ) {ι : Type} [Countable ι] {Q : ι → Set ℂ}
    (hQ : ∀ i, IsCompact (Q i)) (hQc : ∀ i, IsConnected (Q i)) (hQz : ∀ i, z ∈ Q i) (hQH : ∀ i, Q i ⊆ H) :
    ∀ᵐ h ∂b.law, ∀ i, ∃ x : WPField (sd k).r, Good' x ∧ (∃ V : Window, Q i ⊆ points V ∧ V ≤ hWin ∧ AgrW (sd k).r z c V h x.rep) ∧
      ∀ α ∈ A, GoesTo k α b z h (Q i) (F (reduceField (sd k).r (shift x.rep (α * (sd k).σ + c)))) := by
  refine ae_all_iff.2 fun i => ?_
  have hw := ratW_basis (points hWin)
  obtain ⟨l, l1, l2⟩ := hw.ex (Q i) (points hWin) (hQ i) (hQc i) hWin.isOpen (hQH i) subset_rfl
  have hzl : z ∈ points (ratW (points hWin) l).1 := l1 (hQz i)
  set W := ratW (points hWin) l with hW
  have hp : Pair (points hWin) W := hw.pair l
  have hV : W.2 ≤ hWin := subset_closure.trans l2
  have hr : 0 < (sd k).r := N21_2.seed_r_pos (N28_4Fin.good hk)
  have h1 : ∀ᵐ y ∂plaw (sd k), Good' (nf (sd k).r z (-c) y) := by
    have := hG
    rw [← N28_4Fin.law_nf (N28_4Fin.good hk) z (-c)] at this
    exact ae_of_ae_map (N28_4Fin.measurable_nf _ _ _).aemeasurable this
  have h2 : ∀ᵐ y ∂plaw (sd k), ∀ α ∈ A, codeO (sd k) z (α * (sd k).σ) W.1 W.2 (restrictField W.2 y) = N36_2Fin.stp (ray F α z y) W.1 z ∧ Nice (ray F α z y) :=
    (ae_ball_iff hA).2 fun α _ => (ae_codeO hk hF (hp.mono (subset_univ _)) hzl).and (N28_4Fin.ae_ray hk hF α z)
  have h3 := N53_1Fin.to_half' hk (m := b.mean) (N25_6Fin.mean_spec hb).1 (V := W.2) (hp.inside subset_rfl) ⟨z, subset_closure.trans hp.ins.2 hzl⟩
    (Q := fun f => ∃ y : PlaneField, (Good' (nf (sd k).r z (-c) y) ∧ ∀ α ∈ A, codeO (sd k) z (α * (sd k).σ) W.1 W.2 (restrictField W.2 y) =
      N36_2Fin.stp (ray F α z y) W.1 z ∧ Nice (ray F α z y)) ∧ fieldCongr (sd k).r f (restrictField W.2 y)) (fun f f' H => ⟨fun ⟨y, h1, h2⟩ =>
        ⟨y, h1, N29_12Fin.fc_trans (N29_12Fin.fc_symm H) h2⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1, N29_12Fin.fc_trans H h2⟩⟩) (by
      filter_upwards [h1, h2] with y a1 a2
      exact ⟨y, ⟨a1, a2⟩, 0, by simp [N25_2Pin.shift_zero]⟩)
  have h4 : ∀ᵐ h ∂b.law, ∀ α ∈ A, Good k α b z h := (ae_ball_iff hA).2 fun α _ => N64_3Fin.ae_good hk hb hz
  filter_upwards [show ∀ᵐ h ∂b.law, _ from h3, h4] with h ⟨y, ⟨a1, a2⟩, a3⟩ a4
  refine ⟨_, a1, ⟨W.2, l1.trans (subset_closure.trans hp.ins.2), hV, agrW_of hr hV c a3⟩, fun α hα => ?_⟩
  rw [nf_shift hr, show -c + (α * (sd k).σ + c) = α * (sd k).σ by ring]
  exact goTo_of hk hb hz (a4 α hα) hzl l1 (a2 α hα).2 ((codeO_congr a3).trans (a2 α hα).1)

variable {K : ℝ} {u : ℂ}

/-- **The two banks and the two walls.** -/
structure Wld (K : ℝ) (u : ℂ) (g : HField) (Z : BankPair) (n : ℕ) (x : WPField (sd (dual K)).r) (V : Window) (m : ℤ) (E T : Side → ℝ) (κ : Side → ℝ → ℝ) : Prop where
  sub : Qs u n ⊆ points V
  inside : V ≤ hWin
  agr : AgrW (sd (dual K)).r (ctr u) (π * chi (dual K)) V (centeredOut (dual K) g) x.rep
  sht : Sht (trn m (lo K x)) (trn m (up K x))
  right : Lgc u (Z .right) (trn m (lo K x)).pos (E .right) 0 (T .right) (κ .right)
  left : Lgc u (Z .left) (trn m (up K x)).pos (E .left) 0 (T .left) (κ .left)
  outR : ctr u + Complex.exp ((trn m (lo K x)).pos (E .right)) ∉ Qs u n
  outL : ctr u + Complex.exp ((trn m (up K x)).pos (E .left)) ∉ Qs u n

theorem wall_ae (h66 : N56_9Fin.Used66_3) {w : Word} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {P : WPField (sd (dual K)).r → Prop}
    (hP : ∀ᵐ x ∂wpField (sd (dual K)).r, P x) :
    ∀ᵐ g ∂w.field K, ∀ n, ∃ x V m E T κ, P x ∧ Wld K u g (geometricBanks K w u g) n x V m E T κ := by
  have hk : flowing (dual K) := N19_1Cor.dual_flow hK.1
  have hF := N40_2Rep.planeVersion_spec (N28_4Fin.good hk) hk.2
  have hA := wide_ae hk (N47_2Fin.outerSteps_valid K w) (ctr_mem hu) (hP.and (walls_sht hK)) hF (A := {-π/2, π/2}) (by simp) (π * chi (dual K))
    (ι := ℕ) (Q := Qs u) qs_compact (fun n => ((qs_convex n).isPathConnected ⟨_, qs_ctr hu n⟩).isConnected) (qs_ctr hu) (qs_sub hu)
  filter_upwards [N65_4Fin.out_ae w hA, (h66 K w u hK hw hu).1.2.2, (h66 K w u hK hw hu).2] with g hg h1 h2 i
  obtain ⟨x, ⟨hx, sh, elo, eup⟩, ⟨V, v1, v0, v2⟩, hr⟩ := hg i
  obtain ⟨-, hX, -, -, hO⟩ := h1.1
  have hry : ∀ α β : ℝ, α + π = β → GoesTo (dual K) α (w.outerSteps K) (ctr u) (centeredOut (dual K) g) (Qs u i) (planeVersion (sd (dual K))
      (reduceField (sd (dual K)).r (shift x.rep (α * (sd (dual K)).σ + π * chi (dual K))))) →
      GoesTo (dual K) α (w.outerSteps K) (ctr u) (centeredOut (dual K) g) (Qs u i) (ryO K β x) := fun α β e h => by
    have : α * (sd (dual K)).σ + π * chi (dual K) = β * (sd (dual K)).σ := by rw [← e, add_mul]; rfl
    rwa [this] at h
  have g1 := hry (-π/2) (π/2) (by ring) (hr _ (by simp))
  have g2 := hry (π/2) (3*π/2) (by ring) (hr _ (by simp))
  set Z := geometricBanks K w u g with hZ
  have key : ∀ (s : Side) (L : ℝ → ℂ) (e : PlaneRay), ProperLine L → (∀ r, Complex.exp (L r) = e.η r) →
      GoesTo (dual K) s.θ (w.outerSteps K) (ctr u) (centeredOut (dual K) g) (Qs u i) e →
        ∃ E₀ m T κ, Lgc u (Z s) L E₀ m T κ ∧ ctr u + Complex.exp (L E₀) ∉ Qs u i := fun s L e hL he hg => by
    obtain ⟨E₀, y, y1, y3, y2⟩ := hg
    have hsub : (Z s).trace ⊆ Z.closed := fun z hz => N66_1Fin.rim_closed Z (by cases s; exacts [Or.inl hz, Or.inr hz])
    have hst := h2 s
    unfold outwardArrival Arrival.stem at hst
    simp only [add_sub_cancel_right] at hst
    have hp : (halfPath (dual K) s.θ (w.outerSteps K) (ctr u) (centeredOut (dual K) g)).Prefix ((Z s).map (coverOut u)) :=
      ⟨_, N4_1.firstTime_mem _ _, hst⟩
    have hpr := prj_eq (v := ctr u) he
    rw [hpr] at y1 y3
    obtain ⟨y', hy'⟩ : ∃ y' : Trk (fun r => ctr u + Complex.exp (L r)) (ctr u) E₀, y'.crv = y.crv := by
      clear y2; revert y; rw [hpr]; exact fun y => ⟨y, rfl⟩
    obtain ⟨m, T, κ, h1, -⟩ := lgc_of hu (hO.1.1.1 s).1 (((hO.1.1.1 s).2.1).trans hX) (hsub.trans hO.1.2.2.1)
      ((N66_1Fin.out_cont hu).comp_continuousOn (hO.2.1.mono hsub)) y' (fun _ => rfl) hL.cont hL.inj y1 (pre_trans (hy' ▸ y2) hp)
    exact ⟨E₀, m, T, κ, h1, y3⟩
  have t1 : Side.right.θ = -π/2 := by simp [Side.θ, Side.sign]
  have t2 : Side.left.θ = π/2 := by simp [Side.θ, Side.sign]
  obtain ⟨E₁, n, T₁, κ₁, k1, k1'⟩ := key .right _ _ sh.la elo (t1 ▸ g1)
  obtain ⟨E₂, m, T₂, κ₂, k2, k2'⟩ := key .left _ _ sh.lc eup (t2 ▸ g2)
  have j1 : Lgc u (Z .right) (trn n (lo K x)).pos E₁ 0 T₁ κ₁ := { k1 with eq := fun t ht => (k1.eq t ht).trans (dk0 _).symm }
  have j2 : Lgc u (Z .left) (trn n (up K x)).pos E₂ (m - n) T₂ κ₂ :=
    { k2 with eq := fun t ht => (k2.eq t ht).trans (by show _ = deck (m - n) (deck n _); rw [dkk, sub_add_cancel]) }
  have S := sh.turn n
  have hm : m - n = 0 := zero_of (E := fun s => s.select E₂ E₁) (T := fun s => s.select T₂ T₁) (κ := fun s => s.select κ₂ κ₁) hu hO hX S j1 j2
  rw [hm] at j2
  have he : ∀ (y : ℂ), Complex.exp (deck n y) = Complex.exp y := fun y => by rw [show deck n y = y + n * (2 * π * Complex.I) by unfold deck fullTurn; push_cast; ring]; exact Complex.exp_periodic.int_mul n y
  exact ⟨x, V, n, fun s => s.select E₂ E₁, fun s => s.select T₂ T₁, fun s => s.select κ₂ κ₁, hx, v1, v0, v2, S, j1, j2,
    by show ctr u + Complex.exp (deck n _) ∉ _; rw [he]; exact k1', by show ctr u + Complex.exp (deck n _) ∉ _; rw [he]; exact k2'⟩

end IGBlueprint.Lib.N69_2Fin

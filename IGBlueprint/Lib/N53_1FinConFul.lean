import IGBlueprint.Lib.N53_1FinConRdc
import IGBlueprint.Lib.N53_1FinConTwo
import IGBlueprint.Lib.N40_3FinPerBas
import IGBlueprint.Lib.N46_2FinLocG
import IGBlueprint.Lib.N31_6Fin

/-!
# Node 53.1: the walls, the arms and the disks of a label, almost surely in every section

`fits_shf`, `fl_shf`, `beg_shf`: disks and paths in another section of the field. `Ful`: what one field needs outside the cells. `ful_ae`: almost every field has it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N28_2Fin (Co neg ratC discSheet)
open IGBlueprint.Lib.N29_11Fin (sd_r)
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N42_4Fin (r_pos)
open IGBlueprint.Lib.N48_4Fin (deck_neg')

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {w u : ℂ} {h : PlaneField}

/-- The disk on another sheet. -/
def upl (L : Lab) (m : ℤ) : Lab := ⟨L.q, L.ρ, L.N + m⟩

theorem upl_log (L : Lab) (m : ℤ) (z : ℂ) : (upl L m).sh.log z = deck m (L.sh.log z) := by
  show (discSheet 0 _ _).log z = deck m ((discSheet 0 _ _).log z)
  unfold discSheet deck upl
  push_cast; ring

theorem fits_shf {L : Lab} (hL : L.ok ⊤) {g : PlaneField} (hf : Fits p.q p h L g) (hk : flowing p.q) (m : ℤ) : Fits p.q p (shift h (m * p.r)) (upl L m) g := by
  have e : (upl L m).sh = N46_2Fin.lift m L.sh := by
    show discSheet 0 _ _ = _
    unfold N46_2Fin.lift Lab.sh discSheet deck upl
    congr 1; funext z; push_cast; ring
  show fieldCongr _ ((upl L m).sh.field L.win p (shift h (m * p.r))) _
  rw [e, N46_2Fin.field_lift (Lab.ok.le hL) hL.over]
  refine fc_trans ⟨-m, ?_⟩ hf
  have hrσ : (sd p.q).r = fullTurn * p.σ := sd_r hk
  rw [N25_2Pin.shift_shift, hrσ]
  refine (N25_2Pin.shift_zero _).symm.trans ?_
  congr 1; push_cast; ring

theorem disk_shf (hk : flowing p.q) {Q : PlaneField → Prop} (H : ∀ L : Lab, L.ok ⊤ → ∃ g, Q g ∧ Fits p.q p h L g) (m : ℤ) :
    ∀ L : Lab, L.ok ⊤ → ∃ g, Q g ∧ Fits p.q p (shift h (m * p.r)) L g := fun L hL => by
  obtain ⟨g, hg, hf⟩ := H (upl L (-m)) hL
  refine ⟨g, hg, ?_⟩
  have := fits_shf (L := upl L (-m)) hL hf hk m
  have e : upl (upl L (-m)) m = L := by unfold upl; simp
  rwa [e] at this

theorem fl_shf {y : ℝ → ℂ} {t : ℝ} (H : Fl (U := ⊤) hk hG F φ w p h y t) (m : ℤ) : Fl (U := ⊤) hk hG F φ w p (shift h (m * p.r)) (fun r => deck m (y r)) t := by
  obtain ⟨L, g, j, s, s', hL, hg, hf, h1, h2, h3, h4, h5⟩ := H
  have e : ∀ r, Complex.exp (deck m (y r)) = Complex.exp (y r) := fun r => exp_deck' m _
  refine ⟨upl L m, g, j, s, s', hL, hg, fits_shf hL hf hk m, by rw [e]; exact h1, by rw [e, upl_log, h2], h3, h4, ?_⟩
  simp only [e]; exact h5

theorem beg_shf {y : ℝ → ℂ} (H : Beg hk hG F φ w (U := ⊤) h u y) (m : ℤ) : Beg hk hG F φ w (U := ⊤) (shift h (m * p.r)) (deck m u) fun r => deck m (y r) := by
  obtain ⟨L, g, T, hL, hg, hf, h1, h2, ρ, h3, σ, h4, h5⟩ := H
  refine ⟨upl L m, g, T, hL, hg, fits_shf hL hf hk m, by rw [exp_deck']; exact h1, by rw [exp_deck', upl_log, h2], ρ, h3, σ, h4, ?_⟩
  simp only [exp_deck']; exact h5

/-- What one field needs outside the cells, for the label `u` over `w`. -/
structure Ful (p : Seed) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (w u : ℂ) (S : Set Sample) (T : Set ℂ) (g : PlaneField) : Prop where
  wal : ∀ e t, Fl (U := ⊤) hk hG F (aa e) w p g (wlin p (sectorWalls p g) e) t
  arm : ∀ e, ∀ t > 0, Fl (U := ⊤) hk hG F (aa e) w p g (armOf p g u e) t
  cont : ∀ e, Continuous (armOf p g u e)
  zero : ∀ e, ∀ t ≤ 0, armOf p g u e t = u
  disk : ∀ L : Lab, L.ok ⊤ → ∃ g', (Pg hk hG F w S g' ∧ Rs F T g') ∧ Fits p.q p g L g'
  beg : ∀ e, Beg hk hG F (aa e) w (U := ⊤) g u (armOf p g u e)

theorem aa_left : aa .left = 3 * π / 2 := by unfold aa N36_2Fin.ang; simp [Side.select]; ring
theorem aa_right : aa .right = π / 2 := by unfold aa N36_2Fin.ang; simp [Side.select]; ring

theorem aa_apart {e e' : Side} (h : e ≠ e') : N29_11Fin.Apart (aa e) (aa e') := by
  have h1 : aa .left = aa .right + π := by rw [aa_left, aa_right]; ring
  cases e <;> cases e'
  · exact absurd rfl h
  · rw [h1]
    intro n hn
    exact N31_6Fin.apart_pi (aa .right) (-n) (by push_cast; linarith)
  · rw [h1]; exact N31_6Fin.apart_pi _
  · exact absurd rfl h

/-- **Almost every plane field is good for both angles.** -/
theorem pg_ae {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (w : ℂ) {S : Set Sample} (hS : Carrier k S) :
    ∀ᵐ g ∂plaw (sd k), Pg hk hG F w S g := by
  have h1 := ae_all_iff.2 fun e => ae_all_iff.2 fun e' => ae_gp hk hG hF (aa e) (aa e') w hS
  have h2 : ∀ᵐ g ∂plaw (sd k), ∀ e e', e ≠ e' → ∀ i j s t, ln F (aa e) (rs i) g s = ln F (aa e') (rs j) g t →
      N29_11Fin.NR k (N29_11Fin.hd k (aa e) (aa e')) (ln F (aa e) (rs i) g) (ln F (aa e') (rs j) g) s t := by
    refine ae_all_iff.2 fun e => ae_all_iff.2 fun e' => ?_
    by_cases h : e = e'
    · exact ae_of_all _ fun g h' => absurd h h'
    · filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => N29_11Fin.ae_nr frozen27_5 N28_2Proof.n28_2 hk hF (aa_apart h) (rs i) (rs j)] with g hg _ i j using hg i j
  filter_upwards [h1, h2] with g a1 a2
  exact ⟨a1, fun e e' h i j s t hst => ⟨(a2 e e' h i j s t hst).out, (a2 e e' h i j s t hst).rev⟩⟩

variable {K : ℝ} {S : Set Sample} {T : Set ℂ} {v : ℂ}

/-- **The graph of one angle with a given version.** -/
theorem graph_ae (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (u : ℂ) :
    ∀ᵐ g ∂wpField p.r, Gh hk hG F φ (Complex.exp u) g.rep ∧ ∀ m : ℤ, (offGraph (.plane p.r) p (deck m u) (φ * (sd p.q).σ) g.rep).continuation p (deck m u) (φ * (sd p.q).σ) g.rep := by
  have hr := N21_2.seed_r_pos hp
  have h1 := ae_gh frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hp hk (fits_conic hp) hG hF φ (Complex.exp u)
  have h2 := fun m : ℤ => (part_one frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hp hk.2 (fits_conic hp) (u := deck m u) (φ * (sd p.q).σ) trivial).2
  rw [N28_3.plane_background_law hp] at h1
  simp only [N28_3.plane_background_law hp] at h2
  exact (ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable h1).and (ae_all_iff.2 fun m => (ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable (h2 m)).mono fun g h => h.1)

theorem arm_ang (g : PlaneField) (u : ℂ) (e : Side) : armOf p g u e = (regularStart p g u (aa e * (sd p.q).σ)).u := by
  have h : period p.q = 2 * π * chi p.q := by unfold period; ring
  have e1 : (sd p.q).σ = chi p.q := rfl
  cases e
  · rw [aa_left, e1]
    show (regularStart p g u (3 * period p.q / 4)).u = _
    congr 2; rw [h]; ring
  · rw [aa_right, e1]
    show (regularStart p g u (period p.q / 4)).u = _
    congr 2; rw [h]; ring

/-- **Almost every field**, in every section and at every logarithm. -/
theorem ful_ae (hK : narrow K) (hp : p.sector K) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F) (hv : v ≠ 0) (hS : Carrier p.q S) (hT : T.Countable) :
    ∀ᵐ x ∂wpField p.r, ∀ n j : ℤ, Ful p hk hG F v (deck j v.log) S T (shift x.rep (n * p.r)) := by
  have hg := hp.2.2.1
  have hr := N21_2.seed_r_pos hg
  have a1 := ae_all_iff.2 fun e => N40_3Per.base_fl (hk := hk) (hG := hG) hg hF (aa e) v
  have a2 := ae_all_iff.2 fun e => graph_ae hg hk hG hF (aa e) v.log
  have a3 := ae_lift hk hg (fits_conic hg) ((pg_ae hk hG hF v hS).and (rs_ae hk hF hT))
  rw [N28_3.plane_background_law hg] at a3
  have a3 := ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable a3
  filter_upwards [a1, a2, a3, N48_6Fin.realStep K p hK hp] with x b1 b2 b3 b4 n j
  obtain ⟨c1, c2⟩ := b4.shf n
  have hexp : ∀ m : ℤ, Complex.exp (deck m v.log) = v := fun m => by rw [exp_deck', Complex.exp_log hv]
  have harm : ∀ e, armOf p (shift x.rep (n * p.r)) (deck j v.log) e = fun r => deck n ((offGraph (.plane p.r) p (deck (-n + j) v.log) (aa e * (sd p.q).σ) x.rep).u r) := fun e => by
    rw [arm_ang, N46_2Fin.start_shift hr, N46_2Fin.deck_add']; rfl
  have hgh : ∀ e, Gh hk hG F (aa e) v x.rep := fun e => by have := (b2 e).1; rwa [Complex.exp_log hv] at this
  refine ⟨fun e t => ?_, fun e t ht => ?_, fun e => ?_, fun e t ht => ?_, disk_shf hk b3 n, fun e => ?_⟩
  · have h1 := fl_shf (b1 e t) n
    cases e
    · rw [aa_left] at h1 ⊢
      show Fl _ _ _ _ _ _ _ (wallLines p (sectorWalls p _)).2.pos t
      rw [c2.pos]; exact h1
    · rw [aa_right] at h1 ⊢
      show Fl _ _ _ _ _ _ _ (wallLines p (sectorWalls p _)).1.pos t
      rw [c1.pos]; exact h1
  · rw [harm]; exact fl_shf (fl_of_cont rfl (hgh e) ((b2 e).2 _) ht) n
  · rw [harm]; exact (N48_4Fin.deck_cont n).comp ((b2 e).2 _).1.1
  · rw [harm]
    show deck n (OffRay.u _ t) = _
    rw [((b2 e).2 (-n + j)).1.2.1 t ht, N46_2Fin.deck_add']; congr 1; ring
  · rw [harm]
    have h1 := beg_shf (N46_2Fin.beg_of_cont rfl (hgh e) (hexp (-n + j)) trivial ((b2 e).2 (-n + j))) n
    rw [N46_2Fin.deck_add', show n + (-n + j) = j by ring] at h1
    exact h1

end IGBlueprint.Lib.N53_1Fin

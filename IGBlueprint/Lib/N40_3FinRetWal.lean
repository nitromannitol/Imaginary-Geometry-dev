import IGBlueprint.Lib.N40_3FinRetHlp

/-!
# Node 40.3: common points of a conic line and a strand

`line_bd`: at every common point of the line of an origin ray and a strand, whose angles differ by less than `π`, the strand
crosses the line or the common points near this point have at most the dimension of Miller and Wu. As in node 29.12: for
`ρ < avoid q` the conic line is a strand itself; for `avoid q ≤ ρ` it is simple, and the strand can be chosen fresh.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray} {F : WPField (sd p.q).r → PlaneRay}

/-- The dichotomy between a path `f` and all flow paths of angle `φ`. -/
def Few (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ)
    (w : ℂ) (H : PlaneField) (d : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ (u : ℝ → ℂ) (t : ℝ), Fl (U := ⊤) hk hG F φ w p H u t → ∀ s, f s = u t → Bd d (ex f) (ex u) s t

/-- Two good angles with the dichotomy. -/
structure Duo (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
    (β φ : ℝ) (w : ℂ) (g : PlaneField) : Prop where
  fst : Gd hk hG F β w g
  snd : Gd hk hG F φ w g
  rule : ∀ i j s t, ln F β (rs i) g s = ln F φ (rs j) g t →
    Bd (gd p.q (|β - φ| * chi p.q)) (ln F β (rs i) g) (ln F φ (rs j) g) s t

theorem ae_duo (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F) {β φ : ℝ} (w : ℂ)
    (h0 : 0 < |β - φ|) (hπ : |β - φ| < π) : ∀ᵐ g ∂plaw (sd p.q), Duo hk hG F β φ w g := by
  filter_upwards [ae_gd frozen27_3 frozen27_5 @N28_2Proof.n28_2 hk hG hF β w,
    ae_gd frozen27_3 frozen27_5 @N28_2Proof.n28_2 hk hG hF φ w,
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_bd hk hF h0 hπ (rs i) (rs j)] with g a b c using ⟨a, b, c⟩

theorem line_below (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F)
    (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) (hav : p.ρ < avoid p.q) {φ : ℝ} (w : ℂ)
    {α : ℝ} (h0 : 0 < |α - φ|) (hπ : |α - φ| < π) :
    ∀ᵐ H ∂plaw p, Few hk hG F φ w H (gd p.q (|α - φ| * chi p.q)) (lf p S H α 0) := by
  filter_upwards [ae_conic_fl frozen27_3 frozen27_5 @N28_2Proof.n28_2 hp hk hG hF hΦ hS hav w α 0,
    ae_lift hk hp (fits_conic hp) (ae_duo hk hG hF w h0 hπ)] with H h1 h2 u t hu s hs
  have ha := h1 s
  rw [show α + ((0 : ℤ) : ℝ) * p.r / p.σ = α by simp] at ha
  obtain ⟨L, -, -, -, -, hL, -, -, hx, hlog, -, -, -⟩ := id ha
  obtain ⟨g, hg, hf⟩ := h2 L hL
  obtain ⟨i, v, v', -, -, h3, -⟩ := ha.chart hL hg.fst hf hx hlog one_pos
  rw [hs] at hx hlog
  obtain ⟨j, q, q', -, -, h4, -⟩ := hu.chart hL hg.snd hf hx hlog one_pos
  refine Bd.germ h3 h4 (hg.rule i j v q ?_)
  rw [h3.pos, h4.pos, hs]

theorem line_above (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) (hav : avoid p.q ≤ p.ρ) {φ : ℝ} (w : ℂ)
    {α : ℝ} (h0 : 0 < |α - φ|) (hπ : |α - φ| < π) :
    ∀ᵐ H ∂plaw p, Few hk hG F φ w H (gd p.q (|α - φ| * chi p.q)) (lf p S H α 0) := by
  have hχ := chi_pos' hk
  filter_upwards [ae_hlq hp hk hG hS φ α 0, (hS α).seq, ae_con hp hk.2 hΦ α,
    ae_con_inj hp hk.2 hΦ hav α] with H h1 ⟨i, hi⟩ hn hinj u t hu s hs
  obtain ⟨L, g, -, -, -, hL, hg, hfit, hx, hlog, -, -, -⟩ := id hu
  obtain ⟨V, f, δ, hh⟩ := h1 L hL
  set x := Complex.exp (u t) with hxd
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 L.win.isOpen x hx
  obtain ⟨j, v, v', hv, hFr, hgm, hpast⟩ := hu.chart hL hg hfit hx hlog (half_pos hε)
  have hcl : closure (Metric.ball x (ε / 2)) ⊆ points L.win :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hεL)
  have hrd := hg.rd (j + 1)
  have hz : rs j ∈ points L.win := hcl (seed_mem (hrd.ridge) (t := v') hpast)
  have hN : fieldCongr (sd p.q).r (restrictField L.win f) (restrictField L.win g) := by
    rw [hh.field]; exact hfit
  have hpd := hh.pd j (hh.le hz)
  obtain ⟨T, T', hvT, hTa, e, he⟩ := start_plane hpd hrd hh.le hN hz (v := v) fun q hq =>
    hεL (Metric.ball_subset_ball (by linarith) (hpast q (hq.trans hv.le)))
  set c := Passage.fromRay V (rs j) (δ j) (.flow p.q 0 0) φ 0 with hc
  set M := Passage.fromRay ⊤ 0 (S α H) p α 0 with hM
  have hMp : M.pos = pos (con Φ α H) 0 := by
    rw [hM, hi]; exact funext hn.pos_eq
  have hex : ex (lf p S H α 0) = pos (con Φ α H) 0 := by rw [lf_eq hn hi, ← prj_zero, prj_line hn]
  have hcI : ∀ q ≤ T', q ∈ c.I := fun q hq => low_alive hTa hq
  have he2 : ∀ r : Iic T, c.pos (e r) = ln F φ (rs j) g r := fun r => by
    rw [← he r]; exact hpd.fine.pos_eq (hcI _ (e r).2)
  set t' : ℝ := ((e ⟨v, hvT.le⟩ : Iic T') : ℝ) with ht'
  have htI : t' ∈ c.I := hcI _ (e ⟨v, hvT.le⟩).2
  have hg2 : Germ (ln F φ (rs j) g) c.pos v t' := germ_of_iso e he2 ⟨v, hvT.le⟩ hvT
  have hfc : c.fresh t' := fresh_of_fr hpd.fine.isPath htI (Fr.iso e he2 ⟨v, hvT.le⟩ hFr)
  have hsM : s ∈ M.I := by
    have : s ∈ N25_6Fin.Alive (around ⊤ 0) (S α H) := by rw [hi, hn.alive]; trivial
    exact this
  have hfM : M.fresh s := by
    rw [hM, hi]
    refine hn.fresh_iff.2 (fr_of_ridge (hn.ridge 0) (hn.ne_seed s) fun r hr h => hr.ne (hinj ?_))
    simpa [pos] using h
  have hMx : M.pos s = x := by
    rw [hMp, ← hex, hxd, ← hs]; rfl
  have hcx : c.pos t' = x := by rw [hg2.pos, hgm.pos]
  have hmk : L.sh.marked ⊤ (S α H) s 0 := by
    show L.sh.log (Ray.atPoint ⊤ 0 (S α H) s) = deck 0 (Ray.logPath (around ⊤ 0) (S α H) s)
    have h2 : Ray.atPoint ⊤ 0 (S α H) s = x := by
      rw [hi, N29_1.atPoint_sequence (logProps hn).toTipProps, ← hMx, hMp]
      exact (add_zero _).symm
    rw [h2, hlog, ← hs, N29_1.around_top_zero]; rfl
  obtain ⟨⟨O, X, hrule⟩, hbox⟩ := hh.rule j (hh.le hz) s t' ⟨hfM, hfc, hMx.trans hcx.symm⟩
    (by rw [hMx]; exact hx) hmk
  have hoff : c.offset - M.offset = (α - φ) * chi p.q := by
    change (-φ * p.σ - (0 : ℤ) * (sd p.q).r) - (-α * p.σ - (0 : ℤ) * p.r) = (α - φ) * p.σ
    push_cast; ring
  have hMP : IsPath M := by rw [hM, hi]; exact hn.isPath
  have e1 : |(α - φ) * chi p.q| = |α - φ| * chi p.q := by rw [abs_mul, abs_of_pos hχ]
  have key : Bd (gd p.q (|α - φ| * chi p.q)) M.pos c.pos s t' := by
    rw [← e1]
    exact bd_of_box (fun _ => Subset.rfl) hk hMP hpd.fine.isPath hsM htI hrule hbox hoff
      (by rw [e1]; positivity) (by rw [e1]; exact mul_lt_mul_of_pos_right hπ hχ)
  rw [hMp, ← hex] at key
  exact Bd.germ (Germ.refl _ _) (hgm.trans hg2) key

/-- **The dichotomy at the common points of the line of an origin ray and a strand.** -/
theorem line_bd (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F)
    (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) {φ : ℝ} (w : ℂ) {α : ℝ} (h0 : 0 < |α - φ|) (hπ : |α - φ| < π) :
    ∀ᵐ H ∂plaw p, Few hk hG F φ w H (gd p.q (|α - φ| * chi p.q)) (lf p S H α 0) := by
  rcases lt_or_ge p.ρ (avoid p.q) with hav | hav
  · exact line_below hp hk hG hF hΦ hS hav w h0 hπ
  · exact line_above hp hk hG hΦ hS hav w h0 hπ

end IGBlueprint.Lib.N40_3Fin

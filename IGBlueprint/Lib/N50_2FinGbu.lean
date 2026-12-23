import IGBlueprint.Lib.N50_2FinGbt

/-!
# Node 50.2, `LaterStep`: the angle of a late lens

`late_star`: for a cell over a late lens, with the lift `τ` of its secants grounded on the walks of the band, the angle of the lens is the diagonal of `τ`
plus the angle over the target; the multiple of the period is the one of the common disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (br ar0 cl_iff isOpen_H convex_H)
open IGBlueprint.Lib.N57_2Fin (H_ne)
open IGBlueprint.Lib.N47_4Fin (dg)
open IGBlueprint.Lib.N29_5Fin (pk lineArc)

variable {d : Host} {F : SphereMap} {C : Chamber} {Z : BankPair} {Φ : SphereMap} {ζ : ℂ → ℂ} {j : ℤ} {T : Chamber} {l : Lens} {τ Lz : ℂ → ℂ → ℝ}

theorem Late.vals (h : Late d T Φ ζ j l) {z : ℂ} (hz : z ∈ closure H) : localCoord (Φ ∘ l.chart) z ∈ closure H \ {0} ∧
    ζ (localCoord (Φ ∘ l.chart) z) = l.liftMap z + j * (2 * π * Complex.I) ∧ Φ (l.chart (pt z)) = pt (localCoord (Φ ∘ l.chart) z) := by
  obtain ⟨v, hv, e1, e2⟩ := h.val z hz
  have h1 : localCoord (Φ ∘ l.chart) z = v := by show value (Φ (l.chart (pt z))) = v; rw [e1]; rfl
  rw [h1]; exact ⟨hv, e2, e1⟩

/-- One multiple of the period for the late lens. -/
theorem late_int (h : Late d T Φ ζ j l) (hG : Gst Z (pth d) T (Φ ∘ l.chart)) (hτ : PairLift (closure H) (localCoord (Φ ∘ l.chart)) τ)
    (hLz : PairLift (closure H \ {0}) ζ Lz) : ∃ m : ℤ, ∀ z ∈ closure H \ {0}, ∀ w ∈ closure H \ {0}, z ≠ w →
      l.turn z w = Lz (localCoord (Φ ∘ l.chart) z) (localCoord (Φ ∘ l.chart) w) + τ z w + m * (2 * π) := by
  have hsub : H ⊆ closure H \ {0} := fun v hv => ⟨subset_closure hv, H_ne hv⟩
  have hsub' : closure H \ {0} ⊆ closure H := fun z hz => hz.1
  have k1 : PairLift (closure H \ {0}) (fun z => ζ (localCoord (Φ ∘ l.chart) z)) l.turn :=
    pl_congr h.wal.1.1.1.2.2.2.2 (j * (2 * π * Complex.I)) fun z hz => (h.vals hz.1).2.1
  have k2 := pl_comp hLz (N27_3Fin.pairLift_mono hτ hsub') (hG.cont.mono hsub') (fun z hz => (h.vals hz.1).1) (hG.inj.mono hsub')
  exact pair_int hsub hsub' k1 k2

/-- The points of time of a late lens are before the entry. -/
theorem late_time (h : Late d T Φ ζ j l) (hA : ∀ s, Wpa (wal d s)) {s₀ : ℝ} (he : d.V.entry = pt (pk ((wal d .right).pos s₀))) :
    ∃ σ : ℝ → ℝ, StrictMonoOn σ (Ioi 0) ∧ (∀ x ∈ Ioi (0:ℝ), σ x ≤ s₀) ∧ (∀ x ∈ Ioi (0:ℝ), l.liftMap x = (wal d .right).pos (σ x)) ∧
      ∀ x ∈ Ioi (0:ℝ), l.chart (pt x) = pt (pk ((wal d .right).pos (σ x))) := by
  have hl := (hA .right).line
  obtain ⟨hOK, σ, _, W⟩ := N29_7Fin.exists_walls hl (hA .left).line h.wal.1.1.1 h.wal.1.1.2.2
  have hch : ∀ x ∈ Ioi (0:ℝ), l.chart (pt x) = pt (pk ((wal d .right).pos (σ x))) := fun x hx => by
    rw [hOK.chart x ⟨real_cl' x, Complex.ofReal_ne_zero.2 (ne_of_gt hx)⟩, W.right x hx]
  have hpk : ∀ y ∈ Icc (0:ℝ) 1, ∀ s, pt (lineArc (wal d .right).pos y) = pt (pk ((wal d .right).pos s)) → y = Real.sigmoid s := fun y hy s e => by
    have h1 : lineArc (wal d .right).pos (Real.sigmoid s) = pk ((wal d .right).pos s) := by
      rw [N29_5Fin.lineArc_mid (N48_4Fin.sig_mem s), N48_4Fin.lt_sig]
    exact N29_5Fin.lineArc_injOn hl hy ⟨(Real.sigmoid_pos s).le, (N48_4Fin.sig_mem s).2.le⟩ (OnePoint.coe_injective (e.trans (congrArg pt h1.symm)))
  refine ⟨σ, W.rm, fun x hx => ?_, W.right, hch⟩
  obtain ⟨y, y₁, h0, h1, h2, e1, e2⟩ := h.real .right x (by show (0:ℝ) < 1 * x; rw [one_mul]; exact hx)
  rw [hch x hx] at e1
  have k1 := hpk y ⟨h0, h1.trans h2⟩ _ e1.symm
  have k2 := hpk y₁ ⟨h0.trans h1, h2⟩ _ (e2.trans he)
  exact Real.sigmoid_strictMono.le_iff_le.1 (k1 ▸ k2 ▸ h1)

/-- **The multiple of the period of a late lens.** -/
theorem late_dev (h : Late d T Φ ζ j l) (hτ : Grd Z (Φ ∘ l.chart) τ) (hA : ∀ s, Wpa (wal d s))
    {t₀ s₀ : ℝ} {v : ℝ → ℂ} {tt : ℝ → ℝ} (K : Wlk d F Φ ζ j (wk Z .right) t₀ s₀ v tt) {n m : ℤ}
    (hn : ∀ s s', s < s' → s' ≤ s₀ → dev (wal d .right) (wk Z .right) Lz (tt s) s s' (v s) (v s') = n * (2 * π))
    (hm : ∀ z ∈ closure H \ {0}, ∀ w ∈ closure H \ {0}, z ≠ w →
      l.turn z w = Lz (localCoord (Φ ∘ l.chart) z) (localCoord (Φ ∘ l.chart) w) + τ z w + m * (2 * π)) : m = n := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := late_time h hA K.ent
  have hv : ∀ x ∈ Ioi (0:ℝ), localCoord (Φ ∘ l.chart) x = v (σ x) := fun x hx => by
    show value (Φ (l.chart (pt x))) = _
    rw [h4 x hx, K.val _ (h2 x hx)]; rfl
  have p1 : (1:ℝ) ∈ Ioi (0:ℝ) := mem_Ioi.2 one_pos
  have p2 : (2:ℝ) ∈ Ioi (0:ℝ) := mem_Ioi.2 two_pos
  have hlt : σ 1 < σ 2 := h1 p1 p2 one_lt_two
  have hne : ((2:ℝ):ℂ) ≠ ((1:ℝ):ℂ) := fun e => absurd (Complex.ofReal_injective e) (by norm_num)
  have k1 := hn _ _ hlt (h2 2 p2)
  have k2 := hm ((1:ℝ):ℂ) ⟨real_cl' 1, Complex.ofReal_ne_zero.2 one_ne_zero⟩ ((2:ℝ):ℂ) ⟨real_cl' 2, Complex.ofReal_ne_zero.2 two_ne_zero⟩ hne.symm
  have k3 := hτ.arg .right 1 (by show (0:ℝ) ≤ 1 * 1; norm_num) (tt (σ 1)) (K.mem01 _ (h2 1 p1)) (by rw [K.run _ (h2 1 p1), hv 1 p1]) ((2:ℝ):ℂ) (real_cl' 2) hne
    (by rw [hv 2 p2]; exact K.ne (h2 2 p2) hlt)
  have hI : (incidentPair d.k (d.b.walls d.j) .left).1.I = univ := (hA .right).I
  have k4 := h.wal.1.2.1 (σ 1) (by rw [hI]; trivial) (σ 2) (by rw [hI]; trivial) hlt 1 (by show (0:ℝ) < 1 * 1; norm_num) 2 (by show (0:ℝ) < 1 * 2; norm_num)
    (h3 1 p1) (h3 2 p2)
  have k5 : (wal d .right).arg (σ 1) (σ 2) = l.turn ((1:ℝ):ℂ) ((2:ℝ):ℂ) := by
    refine k4.trans ?_
    show _ + (0:ℝ) = _
    rw [add_zero]
  rw [show ((2:ℝ):ℂ) - ((1:ℝ):ℂ) = ((1:ℝ):ℂ) by push_cast; norm_num, N47_2FinLaw.ar0_pos one_pos, zero_add, hv 2 p2] at k3
  rw [hv 1 p1, hv 2 p2] at k2
  unfold dev at k1
  rw [k5, k2, k3] at k1
  have k6 : (m:ℝ) * (2 * π) = n * (2 * π) := by linear_combination k1
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) k6

/-- **The angle of a late lens.** -/
theorem late_star (h : Late d T Φ ζ j l) (hζ : Zet d ζ) (hG : Gst Z (pth d) T (Φ ∘ l.chart)) (hτ : Grd Z (Φ ∘ l.chart) τ) (hA : ∀ s, Wpa (wal d s))
    (hLz : PairLift (closure H \ {0}) ζ Lz) {t₀ s₀ : ℝ} {v : ℝ → ℂ} {tt : ℝ → ℝ} (K : Wlk d F Φ ζ j (wk Z .right) t₀ s₀ v tt) {n : ℤ}
    (hn : ∀ s s', s < s' → s' ≤ s₀ → dev (wal d .right) (wk Z .right) Lz (tt s) s s' (v s) (v s') = n * (2 * π))
    (hE : ∀ v ∈ H, Etg d v = (ζ v).im + dg Lz v + (n - j + ni d - nj d) * (2 * π)) {z : ℂ} (hz : z ∈ H) :
    phs l z = Etg d (localCoord (Φ ∘ l.chart) z) + dg τ z - (ni d - nj d) * (2 * π) := by
  have hsub : H ⊆ closure H \ {0} := fun v hv => ⟨subset_closure hv, H_ne hv⟩
  obtain ⟨m, hm⟩ := late_int h hG hτ.pair hLz
  obtain rfl := late_dev h hτ hA K hn hm
  obtain ⟨hd, hi⟩ := N34_5FinDsk.lift_conf h.wal.1.1.1
  have hiG := hG.inj.mono subset_closure
  have k1 := dg_tendsto hd hi (N27_3Fin.pairLift_mono h.wal.1.1.1.2.2.2.2 hsub) hz
  have k2 := (dg_comp hG.diff hiG (fun z hz => hG.mapsH hz) hζ.diff (hζ.inj.mono hsub) (N27_3Fin.pairLift_mono hLz hsub) hz).add
    (dg_tendsto hG.diff hiG (N27_3Fin.pairLift_mono hτ.pair subset_closure) hz)
  have k3 := dg_rel (U := l.turn) (V := fun z w => Lz (localCoord (Φ ∘ l.chart) z) (localCoord (Φ ∘ l.chart) w) + τ z w) (c := m * (2 * π)) hz k1 k2
    fun w hw hzw => hm z (hsub hz) w (hsub hw) hzw
  have k4 := hE _ (hG.mapsH hz)
  have k5 := congrArg Complex.im (h.vals (subset_closure hz)).2.1
  have k6 : (l.liftMap z + j * (2 * π * Complex.I)).im = (l.liftMap z).im + j * (2 * π) := by simp
  rw [k6] at k5
  have k7 : phs l z = (l.liftMap z).im + dg l.turn z := rfl
  rw [k7]
  linear_combination k3 - k4 - k5

end IGBlueprint.Lib.N50_2Fin

import IGBlueprint.Lib.N27_5FinHRSec

/-!
# Node 27.5, the heights read from the field: the reading of one passage

`reads_of_tip`: if the field of a ray has the boundary value of the bare word in the tip chart at `T`, then the
marked passage of the ray has the readings of the relation `Rd` at `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3Fin (rb isOpen_H Tip)
open IGBlueprint.Lib.N27_5Fin (chartMap tmG)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N25_1Fin (mem_around)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset)
open IGBlueprint.Lib.N24_3Fin (capOf mapOf capOf_trace mapOf_trace)
open IGBlueprint.Lib.N27_1Fin (Lg LogArc Logs phiL aC phys)
open IGBlueprint.Lib.N27_3K4 (Arc log_read arg_near)

/-! ### The deck index -/

theorem deck_sub (m : ℤ) (u v : ℂ) : deck m u - deck m v = deck 0 u - deck 0 v := by
  simp only [deck, Int.cast_zero, mul_zero, zero_mul, add_zero]; ring

theorem secants_deck (I : Set ℝ) (m : ℤ) (v : ℝ → ℂ) : logSecants I (deck m ∘ v) = logSecants I (deck 0 ∘ v) := by
  unfold logSecants liftedSecants
  simp only [Function.comp_apply, deck_sub m]

theorem turn_deck (m : ℤ) (u v : ℂ) : expTurn (deck m u) (deck m v) = expTurn (deck 0 u) (deck 0 v) + m * fullTurn := by
  have h1 : (deck m u = deck m v) = (deck 0 u = deck 0 v) := propext (by
    rw [← sub_eq_zero, deck_sub m, sub_eq_zero])
  have h2 : (deck m u).im = (deck 0 u).im + m * fullTurn := by simp [deck]; ring
  unfold expTurn
  simp only [deck_sub m, h1, h2]
  ring

/-- The heights of a passage from the secants with index zero. -/
theorem hgt_ray {U : Window} {z : ℂ} {g : Ray} {p : Seed} {θ : ℝ} {m : ℤ} {x y : ℝ} :
    hgt (Passage.fromRay U z g p θ m) p.q x y = -θ * p.σ - m * (p.A * fullTurn) +
      chi p.q * (logSecants (Alive (around U z) g) (deck 0 ∘ Ray.logPath (around U z) g) x y +
        expTurn ((deck 0 ∘ Ray.logPath (around U z) g) x) ((deck 0 ∘ Ray.logPath (around U z) g) y)) := by
  have hr : p.r = (p.A + p.σ) * fullTurn := by
    have : fullTurn ≠ 0 := by unfold fullTurn; positivity
    unfold Seed.A; field_simp; ring
  show (-θ * p.σ - m * p.r) + chi p.q * (logSecants (Alive (around U z) g) (deck m ∘ Ray.logPath (around U z) g) x y +
    expTurn (deck m (Ray.logPath (around U z) g x)) (deck m (Ray.logPath (around U z) g y))) = _
  rw [secants_deck, turn_deck, hr]
  show (-θ * p.σ - m * ((p.A + chi p.q) * fullTurn)) + _ = _
  simp only [Function.comp_apply]
  ring

variable {U : Window} {g : Ray} {p : Seed} {θ T β : ℝ} {m : ℤ} {n : ℕ} {z : ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ}
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {Φ : ℂ → ℂ} {t₁ : ℝ} {q : ℝ → ℂ}

/-- **A run in the chart is an arc in the tip chart.** -/
theorem arc_of (hF : Fine (around U z) g) (hT : T ≤ Ray.endTime (around U z) g n) (ho : o.a.w = -(g n).U T)
    (he : EqOn (fun u => phys ((g n).trace T) o (G u) + z) Φ IGBlueprint.H) (h1 : t₁ ∈ Alive (around U z) g)
    (hr : Run Φ (Passage.fromRay U z g p θ m).pos T t₁ q) :
    Arc ((g n).trace T) o G (Alive (around U z) g) (deck 0 ∘ Ray.logPath (around U z) g) q T t₁ := by
  have hg := hF.walks.geo n
  have hexp : ∀ t ∈ Alive (around U z) g, Complex.exp ((deck 0 ∘ Ray.logPath (around U z) g) t) + z =
      (Passage.fromRay U z g p θ m).pos t := fun t ht => by
    show _ = Complex.exp (deck m (Ray.logPath (around U z) g t)) + z
    rw [N29_1.exp_deck, Function.comp_apply, N29_1.exp_deck]
  have hexp' : ∀ t ≤ T, Complex.exp ((deck 0 ∘ Ray.logPath (around U z) g) t) = (g n).η t := fun t ht => by
    have := hexp t ⟨n, ht.trans hT⟩
    rw [ray_pos hF hT ht] at this
    exact add_right_cancel this
  refine ⟨hF.logArc 0, hr.lt, h1, fun u hu => ?_, ?_, hr.cont, hr.inj, hr.zero, hr.up, fun t ht => ?_⟩
  · rw [hexp' u hu]; exact mem_insert_of_mem _ ⟨u, hu, rfl⟩
  · rw [ho, capOf_trace hg hT, mapOf_trace hg hT]
    have h2 : (deck 0 ∘ Ray.logPath (around U z) g) T = (g n).tipLog T := by
      show deck 0 (Ray.logPath (around U z) g T) = _
      rw [(hF.walks.read hT).1]; simp [deck]
    rw [h2]
    refine N27_1Fin.tipLg_lim (hg.2.2.2 T hT).2.1 ?_
    rw [← hexp' _ le_rfl]; exact Complex.exp_ne_zero _
  · have h2 := he (hr.up t ht)
    beta_reduce at h2
    rw [hr.read t ht, ← hexp t (low_alive h1 ht.2)] at h2
    exact (add_right_cancel h2).symm

/-- **The readings of a passage at a tip.** -/
theorem reads_of_tip {O O₁ : Window} {l : Sheet} {h : Fld U} {r : ℚ} {b c : ℚ × ℚ × ℚ} {w : ℚ × ℚ}
    (hF : Fine (around U l.z) g) (hO : O ≤ U) (hl : l.over O) (hT : T ≤ Ray.endTime (around U l.z) g n)
    (hβ : T < β) (hβI : β ∈ Alive (around U l.z) g) (hmk : ∀ t ∈ Ioo T β, l.marked U g t m)
    (hE : Exit (Passage.fromRay U l.z g p θ m) O l.z T r b c w) (hO₁ : O₁ ≤ U) (hcO : rb c ⊆ points O₁)
    (hV : TipVal p (g n) (restrictField (around O₁ l.z) (moveField (around U l.z) l.z (θ * p.σ) h)) T
      (rc c - l.z) (c.2.2 : ℝ) (rp w - l.z)) :
    (∃ Φ, NChart (Rg (Passage.fromRay U l.z g p θ m) T c (rp w)) (rp w) (Passage.fromRay U l.z g p θ m).pos T Φ) ∧
      ∀ Φ, NChart (Rg (Passage.fromRay U l.z g p θ m) T c (rp w)) (rp w) (Passage.fromRay U l.z g p θ m).pos T Φ →
        ∀ A, Lift IGBlueprint.H Φ A →
          ∃ V, Reads p.q O (l.field O p h) (Passage.fromRay U l.z g p θ m) β T Φ A V := by
  set a := Passage.fromRay U l.z g p θ m with ha
  obtain ⟨o, G, k₀, δ, ℓ₁, ℓ₂, ℓ₃, C, L, ho, hb, hI, ht, hval⟩ := hV
  set φ := chartMap (g n) T o G with hφ
  have hd : DifferentiableOn ℂ φ IGBlueprint.H := C.phys_diff
  have N₀ := nchart_of (p := p) (θ := θ) (m := m) hF hT hE.start hE.fresh hd hb hI ht
  have hpathI : IsPath a := hF.isPath
  refine ⟨⟨_, N₀⟩, fun Φ hΦ A hA => ?_⟩
  have he : EqOn (fun u => φ u + l.z) Φ IGBlueprint.H := N₀.unique hΦ hE.next
  have he' : EqOn φ (fun u => Φ u - l.z) IGBlueprint.H := fun u hu => by
    show φ u = Φ u - l.z
    rw [← he hu]; ring
  have hRc : Rg a T c (rp w) ⊆ rb c := (connectedComponentIn_subset _ _).trans Set.sdiff_subset
  have hcO' : rb c ⊆ points O := subset_closure.trans hE.sub
  have hΦO : MapsTo Φ IGBlueprint.H (points O) := fun u hu => hcO' (hRc (hΦ.bij.mapsTo hu))
  -- the branches
  have hA' : Lift IGBlueprint.H (fun u => Φ u - l.z) A := ⟨hA.1, fun u hu => by
    rw [deriv_sub_const]; exact hA.2 u hu⟩
  obtain ⟨n₁, n₂, e1, e2⟩ := turns C L he' hA' (Λ := fun u => l.log (Φ u))
    (hl.1.continuousOn.comp hΦ.diff.continuousOn hΦO) fun u hu => hl.2 _ (hΦO hu)
  -- the index
  have key : ∀ t₁ q, t₁ < β → Run Φ a.pos T t₁ q → Arc ((g n).trace T) o G (Alive (around U l.z) g)
      (deck 0 ∘ Ray.logPath (around U l.z) g) q T t₁ := fun t₁ q h1 hr =>
    arc_of hF hT ho he (low_alive hβI h1.le) hr
  have hn₂ : (n₂ : ℝ) = -m := by
    obtain ⟨t₂, s1, s2, s3, s4, s5⟩ := hE.after hβ
    obtain ⟨q, hq⟩ := hΦ.exists_run s1 ((hpathI.contIcc (localArc_mem hE.fresh.1) s3).mono Ioc_subset_Icc_self)
      (s4.mono Ioc_subset_Icc_self) s5
    have h1 := log_read C L (key t₂ q s2 hq) t₂ ⟨s1, le_rfl⟩
    rw [e2 _ (hq.up t₂ ⟨s1, le_rfl⟩), hq.read t₂ ⟨s1, le_rfl⟩] at h1
    have h2 : l.log (a.pos t₂) = deck m (Ray.logPath (around U l.z) g t₂) := by
      rw [← hF.atPoint_eq (p := p) (θ := θ) (j := m) s3]; exact hmk t₂ ⟨s1, s2⟩
    rw [h2, Function.comp_apply] at h1
    have h3 : ((n₂ : ℂ) + m) * (2 * π * Complex.I) = 0 := by
      simp only [deck, fullTurn] at h1
      push_cast at h1
      linear_combination -h1
    have h4 : (n₂ : ℂ) + m = 0 := (mul_eq_zero.1 h3).resolve_right Complex.two_pi_I_ne_zero
    have h5 : ((n₂ + m : ℤ) : ℂ) = 0 := by push_cast; exact h4
    have h6 : n₂ + m = 0 := by exact_mod_cast h5
    have h7 : ((n₂ + m : ℤ) : ℝ) = 0 := by rw [h6]; simp
    push_cast at h7; linarith
  set κ := chi p.q * (n₁ * fullTurn) + p.A * (n₂ * fullTurn) with hκ
  refine ⟨val0 p.q + (κ - θ * p.σ), ?_, ?_⟩
  · -- the value
    have hφO : MapsTo φ IGBlueprint.H (points (around O₁ l.z)) := fun u hu =>
      mem_around.2 (hcO (mem_rb.2 (cell_subset _ _ _ _ (hb.mapsTo hu)).1))
    have htc : ContinuousOn (tmG p ((g n).trace T) ℓ₁ ℓ₂ ℓ₃) IGBlueprint.H := tmG_contH C L p
    rw [move_pull hO₁ hd hb.injOn hφO htc] at hval
    show Val (pullAdd hWin Φ (fun u => -chi p.q * A u) (l.field O p h)) _
    have hbA : ContinuousOn (fun u => -chi p.q * A u) IGBlueprint.H := continuousOn_const.mul hA.1
    have hfp : pullAdd hWin Φ (fun u => -chi p.q * A u) (l.field O p h) =
        pullAdd hWin Φ (fun u => l.insertion p (Φ u) + -chi p.q * A u) h :=
      field_pull hO hl p hΦ.diff hΦ.bij.injOn hΦO hbA h
    rw [hfp]
    refine val_shift N₀.diff N₀.bij.injOn (fun u hu => hO₁ (mem_around.1 (hφO hu))) (continuousOn_const.add htc)
      he.symm (fun u hu => ?_) hval
    show l.insertion p (Φ u) + -chi p.q * A u =
      θ * p.σ + tmG p ((g n).trace T) ℓ₁ ℓ₂ ℓ₃ u + (κ - θ * p.σ)
    rw [tmG_eq p (l := l) (Φ := Φ) (e1 u hu) (e2 u hu)]
    ring
  · -- the heights
    intro t ht htd t₁ q S h1 hr hS hS0 r hr'
    have ht' : PairLift IGBlueprint.H (fun u => phys ((g n).trace T) o (G u)) t := by
      refine ⟨ht.1, fun x hx y hy hxy => ?_⟩
      have h2 := ht.2 x hx y hy hxy
      have h3 : phys ((g n).trace T) o (G y) - phys ((g n).trace T) o (G x) = Φ y - Φ x := by
        have a1 : phys ((g n).trace T) o (G y) = Φ y - l.z := he' hy
        have a2 : phys ((g n).trace T) o (G x) = Φ x - l.z := he' hx
        rw [a1, a2]; ring
      rw [h3]; exact h2
    filter_upwards [arg_near C L (key t₁ q h1 hr) hS hS0 ht' htd e1 r hr'] with y hy y1 y2 y3
    rw [ha, hgt_ray, hy y1 y2 y3, hκ, hn₂]
    ring

end IGBlueprint.Lib.N27_5FinHR

import IGBlueprint.Lib.N31_1FinMWin
import IGBlueprint.Lib.N27_1Q13Hit

/-!
# Node 31.1, piece M: a helper ray lands on the base of a window

`window_end`: a helper ray which follows a landing model ray through the window of radius `2 a` at `y₀` reaches the bank
point `y₀ + a x` at a live time `τ`, where `x` is the landing point of the model ray. Before `τ` it is inside the window,
and its late secants up to `τ` are read in the small half disc at the point `y₀ + a x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Sees Lands lands_iff LogArc Bk Loc Times ph Ar hdk exists_times exists_loc bk_sub ph_at
  half_hdk real_hdk)
open IGBlueprint.Lib.N28_2Fin (Fine low_alive)
open IGBlueprint.Lib.N25_6Fin (Alive posAt endTime_alive)
open IGBlueprint.Lib.N27_1Q13 (modelU modelU_open modelU_sc zero_modelU late_neBot exists_bound exists_end eventually_left
  arg_end log_diff wall_index deck_zero)

local notation "V₀" => around hWin Complex.I

variable {k θ : ℝ} {d : Side} {U : Window} {z z' : ℂ} {γ' g : Ray} {e : PlaneRay} {q y₀ a : ℝ}

/-- **A helper ray lands on the base of a window.** -/
theorem window_end (hk : flowing k) (hγ' : Fine (around U z') γ') (hg : Fine V₀ g) (he : N29_7Fin.Fine e)
    (ha : 0 < a) (ha1 : a ≤ 1) (hbk : ∀ x ∈ Ioo (-(2 * a)) (2 * a), y₀ + x ∈ Bk d e q) {O : Set ℂ} (hO : IsOpen O)
    (hOU : closure O ⊆ points U) (hφO : ∀ w ∈ hdk (2 * a), ph e q y₀ w + z ∈ O) {S : Set ℝ} (hland : Lands k d S g)
    (hsee : Sees k U z' θ (hCap 2) (fun u => ph e q y₀ (a * u) + z) (fun u => Ar e q y₀ (a * u) (a * u)) g γ') :
    z' = ph e q y₀ (a * Complex.I) + z ∧ ∃ x ∈ S, |x| < 2 ∧ ∃ τ ∈ Alive (around U z') γ',
      (Passage.ray U z' γ' k θ).pos τ = ph e q y₀ ((a * x : ℝ) : ℂ) + z ∧
      (∀ v < τ, ∃ u ∈ halfDisk (2 * a), (Passage.ray U z' γ' k θ).pos v = ph e q y₀ u + z) ∧
      ∀ r T, Loc d e q (y₀ + a * x) r T → ∀ᶠ v in 𝓝[<] τ, ∃ u ∈ halfDisk r,
        (Passage.ray U z' γ' k θ).pos v = ph e q (y₀ + a * x) u + z ∧
        (Passage.ray U z' γ' k θ).arg v τ =
          (((0 : ℝ) : ℂ) - u).arg + ((d.select (0 : ℤ) 1 : ℤ) : ℝ) * fullTurn + Ar e q (y₀ + a * x) u ((0 : ℝ) : ℂ) := by
  obtain ⟨hball, -, x, hxS, hx2, j, ⟨hpos, hterm⟩, hgap⟩ := (lands_iff hg).1 hland
  set m := Passage.ray hWin Complex.I g k 0 with hm
  set b := Passage.ray U z' γ' k θ with hb
  set J := Alive V₀ g with hJ
  set v := deck 0 ∘ Ray.logPath V₀ g with hv
  set w := deck 0 ∘ Ray.logPath (around U z') γ' with hw
  have hvA : LogArc J v := hg.logArc 0
  have hwA : LogArc (Alive (around U z') γ') w := hγ'.logArc 0
  have hn : J.Nonempty := ⟨_, endTime_alive 0⟩
  have hNB := late_neBot hvA.op hn
  have hj : j = d.select 0 1 := by
    refine wall_index hk (d := d) ?_
    have h1 : (0 : ℝ) = (-0 * _ - ((0 : ℤ) : ℝ) * _) + (j : ℝ) * period k +
      d.select (-lam k) (lam k - period k) - d.sign * lam k := hgap
    simpa using h1
  -- the model ray
  have hme : ∀ t, m.pos t = Complex.exp (v t) + Complex.I := fun t => rfl
  have hmH : ∀ t ∈ J, m.pos t ∈ halfDisk 2 := fun t ht => by
    refine ⟨?_, mem_ball_zero_iff.2 (hball t ht)⟩
    rw [show m.pos t = _ from hg.pos_eq ht]
    exact N25_6Fin.mem_around_hWin.1 (hg.walks.pos_mem ht)
  have hcap : points (hCap 2) = halfDisk 2 := (N26_2.isOpen_halfDisk 2).interior_eq
  have hJe : {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} = J := by
    ext t
    exact ⟨fun h => h.1, fun h => ⟨h, fun s hs => by rw [hcap]; exact hmH s (low_alive h hs)⟩⟩
  -- the change of time
  obtain ⟨ω, o1, o2, o3, o4, o5, G, G1, G2, G3, G4⟩ := hsee
  change StrictMonoOn ω {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} at o1
  change ContinuousOn ω {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)} at o2
  change ∀ t ∈ {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)}, ω t ∈ Alive (around U z') γ' at o4
  change ∀ t ∈ {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)}, b.pos (ω t) = ph e q y₀ (a * m.pos t) + z at o5
  change ∀ t ∈ {t | t ∈ m.I ∧ ∀ s ≤ t, m.pos s ∈ points (hCap 2)},
    Ray.logPath (around U z') γ' (ω t) = Ray.logPath V₀ g t + G (m.pos t) at G4
  change ∀ u ∈ points (hCap 2), (u - Complex.I) * Complex.exp (G u) = ph e q y₀ (a * u) + z - z' at G2
  change (G Complex.I).im = Ar e q y₀ (a * Complex.I) (a * Complex.I) at G3
  rw [hJe] at o1 o2 o4 o5 G4
  rw [hcap] at G1 G2
  have hI2 : Complex.I ∈ halfDisk 2 := by simpa [modelU] using zero_modelU
  have hz' : z' = ph e q y₀ (a * Complex.I) + z := by
    have h1 := G2 _ hI2
    rw [sub_self, zero_mul] at h1
    exact (sub_eq_zero.1 h1.symm).symm
  -- the landing point
  set c : ℝ := a * x with hc
  have hcR : c ∈ Ioo (-(2 * a)) (2 * a) := by
    have h1 := abs_lt.1 hx2
    constructor <;> nlinarith [h1.1, h1.2]
  obtain ⟨T, hT1, hT2, hT3⟩ := exists_times he q
  have hT : Times e q T := ⟨hT1, hT2, hT3⟩
  have hvis := (hT.val _ (bk_sub (hbk c hcR))).1
  have hmv : ∀ w : ℂ, ph e q (y₀ + c) (w - c) = ph e q y₀ w := fun w => by rw [ph_move, add_sub_cancel]
  have hseat : Tendsto (fun t => (a : ℂ) * m.pos t - c) (late J) (𝓝 0) := by
    have h1 := (hpos.const_mul (a : ℂ)).sub_const (c : ℂ)
    rwa [show (a : ℂ) * (x : ℂ) - (c : ℂ) = 0 by rw [hc]; push_cast; ring] at h1
  have hsH : ∀ t ∈ J, (a : ℂ) * m.pos t ∈ halfDisk (2 * a) := fun t ht => seat_in ha (hmH t ht)
  have hsI : ∀ t ∈ J, 0 < ((a : ℂ) * m.pos t - c).im := fun t ht => by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact (hsH t ht).1
  have hlateJ : ∀ᶠ t in late J, t ∈ J := by
    obtain ⟨t, ht⟩ := hn
    exact mem_of_superset (N25_6Fin.late_mem ht) inter_subset_left
  have hφc : ph e q (y₀ + c) 0 = ph e q y₀ (c : ℂ) := by rw [ph_move, add_zero]
  have hblim : Tendsto (fun t => b.pos (ω t)) (late J) (𝓝 (ph e q y₀ (c : ℂ) + z)) := by
    have h1 : Tendsto (fun t => ph e q (y₀ + c) ((a : ℂ) * m.pos t - c) + z) (late J) (𝓝 (ph e q y₀ (c : ℂ) + z)) := by
      rw [← hφc]
      refine Tendsto.add_const z ((ph_at he hvis).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hseat, ?_⟩))
      filter_upwards [hlateJ] with t ht using (hsI t ht).le
    refine h1.congr' ?_
    filter_upwards [hlateJ] with t ht
    rw [hmv]; exact (o5 t ht).symm
  have hbp : ∀ t ∈ Alive (around U z') γ', b.pos t = posAt (around U z') γ' t + z' := fun t ht => hγ'.pos_eq ht
  -- the landing time
  have hxO := hφO _ (real_hdk hcR)
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO _ hxO
  obtain ⟨n, hn'⟩ := exists_bound hγ' hn hvA.low o1 o2 o3 o4 (isCompact_closedBall (ph e q y₀ (c : ℂ) + z) (ε / 2))
    ((closedBall_subset_ball (by linarith)).trans (hεO.trans (subset_closure.trans hOU))) (by
      filter_upwards [hblim.eventually (closedBall_mem_nhds _ (half_pos hε)), hlateJ] with t ht htJ
      rwa [← hbp _ (o4 t htJ)])
  obtain ⟨τ, hτn, him, hωτ⟩ := exists_end hvA.op hvA.low hn o1 o2 o3 hn'
  have hτ : τ ∈ Alive (around U z') γ' := ⟨n, hτn⟩
  refine ⟨hz', x, hxS, hx2, τ, hτ, ?_, fun y hy => ?_, fun r T hL => ?_⟩
  · refine tendsto_nhds_unique ?_ hblim
    have h1 : Tendsto (fun t => posAt (around U z') γ' (ω t) + z') (late J) (𝓝 (posAt (around U z') γ' τ + z')) :=
      ((hγ'.walks.continuousAt_pos hτ).tendsto.comp (hωτ.mono_right nhdsWithin_le_nhds)).add_const z'
    rw [← hbp τ hτ] at h1
    refine h1.congr' ?_
    filter_upwards [hlateJ] with t ht using (hbp _ (o4 t ht)).symm
  · have h1 : y ∈ ω '' J := by rw [him]; exact hy
    obtain ⟨t, ht, rfl⟩ := h1
    exact ⟨_, hsH t ht, o5 t ht⟩
  -- the secants
  refine eventually_left hn o1 him ?_
  have hx0 : (x : ℂ) - Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
  have hexp : ∀ t, Complex.exp (v t) = m.pos t - Complex.I := fun t => by rw [hme]; ring
  obtain ⟨A, hA, hA1, hA2⟩ := exists_lift (q := q) (y₀ := y₀) he ha ha1
  have hvU : ∀ t ∈ J, Complex.exp (v t) ∈ modelU := fun t ht => by
    show Complex.exp (v t) + Complex.I ∈ halfDisk 2; rw [← hme]; exact hmH t ht
  have hge : ∀ u ∈ modelU, u * Complex.exp (G (u + Complex.I)) = wmap e q y₀ a u := fun u hu => by
    have h1 := G2 _ hu
    rw [add_sub_cancel_right, hz'] at h1
    rw [h1]; unfold wmap; ring
  have hend := arg_end hwA hvA hn o1 o2 o3 hτ him hωτ hx0
    (by simp only [hexp]; exact hpos.sub_const Complex.I)
    modelU_open modelU_sc zero_modelU (wmap_diff he ha) (wmap_inj he ha ha1) hvU hA hA1
    (g := fun u => G (u + Complex.I))
    (log_diff modelU_open modelU_sc zero_modelU (wmap_diff he ha) (wmap_inj he ha ha1)
      (G1.comp (by fun_prop) fun u hu => hu) hge) hge
    (by show (G (0 + Complex.I)).im = A 0 0
        rw [hA2 0 zero_modelU, zero_add]; exact G3)
    (fun t ht => by
      show deck 0 (Ray.logPath (around U z') γ' (ω t)) = deck 0 (Ray.logPath V₀ g t) + G (Complex.exp (v t) + Complex.I)
      rw [deck_zero, deck_zero, G4 t ht, hme])
  -- late positions are in the small half disc
  have hsm : ∀ᶠ t in late J, (a : ℂ) * m.pos t - c ∈ halfDisk r := by
    filter_upwards [hseat.eventually (ball_mem_nhds _ hL.rpos), hlateJ] with t h1 h2 using ⟨hsI t h2, h1⟩
  have hev : ∀ t, (a : ℂ) * (Complex.exp (v t) + Complex.I) = a * m.pos t := fun t => by rw [hme]
  filter_upwards [hend, hterm, hlateJ, hsm] with t h1 h2 ht hts
  refine ⟨_, hts, by rw [hmv]; exact o5 t ht, ?_⟩
  have h3 := h1 _ (Ar e q (y₀ + c) ((a : ℂ) * m.pos t - c) ((0 : ℝ) : ℂ)) h2.2 (by
    have h4 := (hL.ar_cont he) ((a : ℂ) * m.pos t - c, ((0 : ℝ) : ℂ)) ⟨half_hdk hts,
      real_hdk ⟨by linarith [hL.rpos], hL.rpos⟩, fun _ => hts.1⟩
    have h5 : Tendsto (fun y => Ar e q (y₀ + c) ((a : ℂ) * m.pos t - c) ((a : ℂ) * m.pos y - c)) (late J)
        (𝓝 (Ar e q (y₀ + c) ((a : ℂ) * m.pos t - c) ((0 : ℝ) : ℂ))) := by
      refine h4.tendsto.comp (f := fun y => ((a : ℂ) * m.pos t - c, (a : ℂ) * m.pos y - c))
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds (by simpa using hseat), ?_⟩)
      filter_upwards [hsm] with y hy using ⟨half_hdk hts, half_hdk hy, fun _ => hts.1⟩
    refine h5.congr' ?_
    filter_upwards [hsm, hlateJ] with y hy hyJ
    have h6 := lift_agree he ha hA hA1 hA2 hL (hvU t ht) (hvU y hyJ) (by rw [hev]; exact hts) (by rw [hev]; exact hy)
    rw [h6, hev, hev])
  have h5 : ((x : ℂ) - m.pos t).arg = (((0 : ℝ) : ℂ) - ((a : ℂ) * m.pos t - c)).arg := by
    rw [show (((0 : ℝ) : ℂ) - ((a : ℂ) * m.pos t - c)) = (a : ℂ) * ((x : ℂ) - m.pos t) by rw [hc]; push_cast; ring,
      Complex.arg_real_mul _ ha]
  rw [← h5, ← hj]
  exact h3

end IGBlueprint.Lib.N31_1Fin

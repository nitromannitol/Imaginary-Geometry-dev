import IGBlueprint.Lib.N72_0FinJrn
import IGBlueprint.Lib.N68_3FinRot

/-!
# Node 72.0, JoinStep: the germs of the banks

`germ_det`: from the wish for the turned later path and the two charts to the germ of the banks of the whole path. `germ_ae`: almost surely, for every legal word with
the right total weight and `kap`, as soon as its marks are away from the driver after some time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Ltc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N72_0Fin.Vis
open IGBlueprint.Lib.N72_0Fin.Car
open IGBlueprint.Lib.N72_0Fin.Loc
open IGBlueprint.Lib.N72_0Fin.Loj (nrm kap)
open IGBlueprint.Lib.N27_3K8 (Ob)

variable {K : ℝ} {p : Seed} {r : Radial} {T : ℝ≥0}

/-- The later path, turned to the start 0. -/
def tr0 (r : Radial) (T : ℝ≥0) : Radial := ⟨fun t => r.W (T + t) - r.W T, fun _ _ => 0, ⊤⟩

theorem germ_det (hw : Whole r) (hA : AllGen r.W) (hA' : AllGen (r.rest T).W) (hA0 : AllGen (tr0 r T).W) {V O : Window} {c : Side → Fld O → RayPath}
    (hO : ∀ m : ℂ → ℝ, Ob (.proper dWin m) 0 V O) (hV : closure (points V) ⊆ Metric.ball 0 1) (hl : ∀ s φ, Ln p V (rayDecode (c s φ)))
    {B₂ O₂ : Window} {c₂ : Side → Fld O₂ → RayPath} (hl₂ : ∀ s φ, Ln p B₂ (rayDecode (c₂ s φ)))
    {φ ψ : Fld O} {φ₂ : DiskField} (hwish : Wish V O c (tr0 r T).W (-ψ))
    (ht : ∀ s, On (trn (-(r.W T))) (rayDecode (c s φ)).tipLog (rayDecode (c s ψ)).tipLog ((rayDecode (c s φ)).exitTime V) ((rayDecode (c s ψ)).exitTime V))
    (hc : ∀ s, On (dat (Us r.W T) T (Fs r.W T) 0).E (rayDecode (c s φ)).tipLog (rayDecode (c₂ s (restrictField O₂ φ₂))).tipLog
      ((rayDecode (c s φ)).exitTime V) ((rayDecode (c₂ s (restrictField O₂ φ₂))).exitTime B₂)) :
    Germ B₂ O₂ c₂ r φ₂ := by
  obtain ⟨⟨Z', hZ'⟩, hW⟩ := hwish (tr0 r T) rfl hA0
  have hWe : (tr0 r T).W = fun t => (r.rest T).W t + -(r.W T) := rfl
  have hZr : Is Z' (liftC (r.rest T)) := by rwa [← lift_add hA' hA0 hWe]
  intro Z hZ s
  have S : Aft r T (r.rest T) Z' := ⟨⟨0, fun t => (add_zero _).symm⟩, N61_2Fin.whole_rest hw hA T, hA', hZr⟩
  have h1 := bk_carry (m := 0) hw hA rfl S hZ s
  have hn := fun t ht => (hl s φ).neg (hO 0).zero hV (s := t) ht
  -- the later banks are the line of the later field
  have h2 : Same (Vis.bk (r.rest T) Z' s) (LSet (c s) V φ) := by
    have h3 := hW Z' hZ' s
    rw [neg_neg] at h3
    have hE : Li (trn (-(r.W T))) := (tdat_good _ N26_4Fin.disk_data).li (by rw [pD]; exact subset_rfl)
    have h4 := on_same hE (hl s φ).lin hn (hl s ψ).lin (ht s)
    obtain ⟨R, hR⟩ := h3.trans h4
    refine ⟨R, fun u hu => ?_⟩
    have hre : (trn (-(r.W T)) u).re = u.re := by simp [trn]
    rw [← bk_turn hWe, hR _ (by rwa [hre])]
    constructor
    · rintro ⟨u', hu', e⟩; rwa [← show u' = u from add_right_cancel e]
    · exact fun h => ⟨u, h, rfl⟩
  have hE : Li (dat (Us r.W T) T (Fs r.W T) 0).E := (dat_good (norm_inv (T := T) hA) N26_4Fin.disk_data).li (by rw [pD]; exact subset_rfl)
  have h5 := on_same hE (hl s φ).lin hn (hl₂ s _).lin (hc s)
  have h6 : Same (Vis.bk (r.rest T) Z' s ∩ {v | v.re < 0}) (LSet (c s) V φ) := by
    obtain ⟨R, hR⟩ := h2
    refine ⟨min R 0, fun v hv => ?_⟩
    rw [← hR v (hv.trans_le (min_le_left _ _))]
    exact ⟨fun h => h.1, fun h => ⟨h, hv.trans_le (min_le_right _ _)⟩⟩
  refine (h1.trans (h6.image hE (fun v hv => hv.2) ?_)).trans h5.symm
  rintro _ ⟨t, ht, rfl⟩
  exact hn t ht

/-- **The germs of the banks, for all words with the right total weight and `kap`.** -/
theorem germ_ae (hp : p.sector K) (H : OneMark K p) (h72 : N72_2Fin.Stm72_2) (hρ : avoid K ≤ (p.exteriorSeed K).ρ) :
    ∃ c : (n : ℕ) → Side → Fld (sO n) → RayPath, (∀ n s, Reads p (s.θ+π) (sB n) (sO n) (c n s)) ∧ (∀ n s φ, Ln p (sB n) (rayDecode (c n s φ))) ∧
      ∀ (a : CircleWord) (C : ℝ), a.legal → a.total = (p.exteriorSeed K).ρ → kap K C a = kp K p →
        ∀ᵐ x ∂diskK K p.b C a, Whole x.1 → AllGen x.1.W → (∃ T, ∀ t ≥ T, ∀ i, x.1.gap a i t ∈ Ioo 0 (2 * π)) → (∃ i j, ∀ t, x.1.gap a i t < x.1.gap a j t) →
          ∃ n, Germ (sB n) (sO n) (c n) x.1 (-x.2) := by
  have hq : flowing p.q := ⟨hp.2.2.1.1, N40_2Rep.sector_q_lt hp⟩
  have hρ' : -2 < (p.exteriorSeed K).ρ := by unfold avoid at hρ; linarith [hp.1]
  have hO : ∀ n (m : ℂ → ℝ), Ob (.proper dWin m) 0 (sB n) (sO n) := fun n m => s_ob n (b := .proper dWin m) (sO_disk n)
  choose c hc hl using fun (n : ℕ) (s : Side) => exists_nice hp.2.2.1 hq (s.θ+π) (hO n 0)
  refine ⟨c, hc, hl, fun a C ha ht hk => ?_⟩
  obtain ⟨N, hN1, hN2, hN3⟩ := null_set hp H h72 hρ (hO 0) (sB_ball 0) (hc 0) (hl 0)
  have h1 : ∀ T : ℚ≥0, ∀ᵐ x ∂diskK K p.b C a, _ := fun T => late_wish hp hρ' (O := sO 0) (ρ := 1 / 2) (by norm_num)
    (fun z hz => by unfold sO at hz; rw [pts, mem_ball_zero_iff] at hz; simpa using hz) (hO 0 0).le hN1 hN3 ha ht hk (T : ℝ≥0)
  have h2 : ∀ T : ℚ≥0, ∀ s : Side, ∀ᵐ x ∂diskK K p.b C a, _ := fun T s => turn_on (T := (T : ℝ≥0)) hp ha ht (hO 0) (sB_ball 0) (hc 0 s) (hl 0 s)
  have h3 : ∀ T : ℚ≥0, ∀ n, ∀ s : Side, ∀ᵐ x ∂diskK K p.b C a, _ := fun T n s => chart_on (T := (T : ℝ≥0)) hp ha ht (hO 0 0) (sB_ball 0) (hO n 0).le
    (fun U m h => s_ob n (b := .proper U m) h) (hc 0 s) (hl 0 s) (hc n s) (hl n s)
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 fun T => ae_all_iff.2 (h2 T), ae_all_iff.2 fun T => ae_all_iff.2 fun n => ae_all_iff.2 (h3 T n), rg_ae (C := C) hp ha] with x x1 x2 x3 x4 hw hA ⟨T₀, hT₀⟩ ⟨i, j, hij⟩
  obtain ⟨M, hM⟩ := exists_nat_ge T₀
  have hM' : T₀ ≤ ((M : ℚ≥0) : ℝ≥0) := by rwa [NNRat.cast_natCast]
  obtain ⟨n, hn⟩ := sO_low (U := Us x.1.W ((M : ℚ≥0) : ℝ≥0)) (by
    rw [pts_Us hA]
    have h5 := (hA.gen0 ((M : ℚ≥0) : ℝ≥0)).2.2.1.mapsTo (show (0 : ℂ) ∈ D by simp [D])
    rwa [IGBlueprint.Lib.radialInv_zero (cont_on hA)] at h5)
  refine ⟨n, ?_⟩
  have hA' : AllGen (x.1.rest ((M : ℚ≥0) : ℝ≥0)).W := N28_1Fin.allGen_shift hA _
  have hA0 : AllGen (tr0 x.1 ((M : ℚ≥0) : ℝ≥0)).W := by
    have := N68_3Fin.allGen_turn hA' (-(x.1.W ((M : ℚ≥0) : ℝ≥0)))
    rwa [show (fun s => -(x.1.W ((M : ℚ≥0) : ℝ≥0)) + (x.1.rest ((M : ℚ≥0) : ℝ≥0)).W s) = (tr0 x.1 ((M : ℚ≥0) : ℝ≥0)).W from funext fun s => neg_add_eq_sub _ _] at this
  have y1 := x1 M ⟨i, j, hij _⟩ fun k t ht => hT₀ t (hM'.trans ht) k
  have e : (Lt K p a ((M : ℚ≥0) : ℝ≥0) x).1 = x.1.rest ((M : ℚ≥0) : ℝ≥0) := by rw [Lt, N24_2Fin.Rm_eq _ _ _ _ x4.1]
  unfold cdn at y1
  rw [e] at y1
  have y2 := hN2 (tr0 x.1 ((M : ℚ≥0) : ℝ≥0)).W _ hA0.cont y1
  exact germ_det (T := ((M : ℚ≥0) : ℝ≥0)) hw hA hA' hA0 (hO 0) (sB_ball 0) (hl 0) (hl n) (ψ := restrictField (sO 0) (-(nrm K a.total ((Lt K p a M x).2, x.1.W M)))) (by
      rw [restrict_neg (hO 0 0).le, neg_neg]; exact y2) (fun s => x2 M s) (fun s => x3 M n s hn)

end IGBlueprint.Lib.N72_0Fin.Ltc

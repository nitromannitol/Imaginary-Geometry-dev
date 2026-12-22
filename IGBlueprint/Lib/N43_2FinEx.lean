import IGBlueprint.Lib.N43_2FinCopy
import IGBlueprint.Lib.N43_2FinLate

/-!
# Node 43.2: the exits of a ray

`exit_codes`: along an increasing sequence of windows the exit positions of the ray are fixed measurable functions of the field.
`exits_late`: the exit times go to the end of the ray, if the exit positions do not accumulate in the windows or in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N43_1Fin (gr measurable_gr codeO measurable_codeO inside_around zero_around half_greenian)
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

variable {k θ : ℝ} {b : Steps} {z : ℂ} {W O : Window} {h : HField}

theorem finish_prefixTo {e : PlaneRay} {T : ℝ} (h : e.geometricTo T) : (e.prefixTo T).finish = pt (e.η T) := by
  have h1 := N30_1RayPrefix.prefixTo_map_eq_raw h 0
  dsimp only at h1
  have h2 := N6_3Fin.map_finish_of (N5_2.continuous_translate 0) (e.prefixTo T)
  rw [h1, N4_3Rep.finish_ofRaw] at h2
  have h3 : N30_1PrefixParts.prefixParam (fun t => e.η t + 0) 0 T ((1 : unitInterval) : ℝ) = e.η T := by
    unfold N30_1PrefixParts.prefixParam
    rw [ite_eq_right (by norm_num)]
    simp
  have h4 : pt (e.η T) = translate 0 (e.prefixTo T).finish := by rw [← h2, ← h3]; rfl
  rw [h4]
  induction (e.prefixTo T).finish using OnePoint.rec with
  | infty => rfl
  | coe w => show pt w = pt (w + 0); rw [add_zero]

/-- The exit position from `W`, read from the field on `O`. -/
def ev (k θ : ℝ) (z : ℂ) (W O : Window) (g : Fld O) : ℂ := value (rd k θ z W O g).finish + z

theorem measurable_ev (hk : flowing k) (hF : ∃ F, PlaneVersion (sd k) F) (hz : z ∈ points W) (hWO : insideCompactly W O) :
    Measurable (ev k θ z W O) :=
  (N1_1.measurable_value.comp (N1_1.measurable_finish.comp ((measurable_gr (good hk) (zero_around hz) (inside_around hWO) hF).comp
    ((N21_2Fin.measurable_reduce _).comp (N28_2Fin.measurable_moveField N28_2Fin.around_maps))))).add_const z

/-- **The exit of the ray from a window.** -/
theorem exit_code (hk : flowing k) (hF : ∃ F, PlaneVersion (sd k) F) (hb : b.valid) (hz : z ∈ points W)
    (hWc : IsConnected (points W)) (hOc : IsConnected (points O)) (hWO : insideCompactly W O) (hO : insideCompactly O hWin) :
    ∀ᵐ h ∂b.law, ∃ T ∈ Lv k θ b z h, (∀ t < T, Xr k θ b z h t ∈ points W) ∧ Xr k θ b z h T ∉ points W ∧
      ev k θ z W O (restrictField O h) = Xr k θ b z h T := by
  have hW : insideCompactly W hWin := ⟨hWO.1, hWO.2.trans (subset_closure.trans hO.2)⟩
  have hzH : z ∈ H := hW.2 (subset_closure hz)
  filter_upwards [half_code (θ := θ) hk hF hb hz hWc hOc hWO hO, ae_rg_half (θ := θ) hk hb hzH] with h h1 hr
  have h0 := zero_around hz
  have hWi := inside_around (z := z) hW
  obtain ⟨n, hn⟩ := N25_1Fin.exists_level hr.ex hWi
  have hn' := subset_closure.trans hn
  have ha := hr.adm n
  have hw := N28_2Fin.walks_of_rg hr
  rw [hr.stop_eq h0 hWi hn'] at h1
  set γ := halfRay k θ b z h
  set T := (γ n).exitTime (around W z) with hTd
  have hT : T ≤ Ray.endTime (around hWin z) γ n := ha.le_exit h0 hn'
  have hl := ha.leaves_sub h0 hn'
  have e1 : ((γ n).exitRay (around W z)).exitTime (around W z) = T := ha.exitTime_restrict h0 hn'
  have e2 : ((γ n).exitRay (around W z)).exitPath (around W z) = (γ n).prefixTo T :=
    N22_1Fin.exitPath_congr (V := around W z) (a := (γ n).exitRay (around W z)) (b := γ n) (e1.trans rfl)
      (fun t ht => ((N22_1Fin.SamePast.absolute (γ n) T).η (mem_Iic.2 (e1 ▸ ht))).symm)
  rw [e2] at h1
  refine ⟨T, ⟨n, hT⟩, fun t ht => ?_, ?_, ?_⟩
  · show posAt _ _ _ + z ∈ _
    rw [(hw.read (ht.le.trans hT)).2]; exact N25_1Fin.mem_around.1 (hl.2 t ht)
  · show posAt _ _ _ + z ∉ _
    rw [(hw.read hT).2]; exact fun h => hl.1 (N25_1Fin.mem_around.2 h)
  · show value (rd k θ z W O (restrictField O h)).finish + z = posAt _ _ _ + z
    rw [h1, finish_prefixTo (ha.geometricTo_le hT), (hw.read hT).2]
    rfl

/-- Windows which increase to a part of the half-plane. -/
structure Levels (D : ℕ → Window) (z : ℂ) : Prop where
  mem : ∀ n, z ∈ points (D n)
  conn : ∀ n, IsConnected (points (D n))
  step : ∀ n, insideCompactly (D n) (D (n + 1))
  inH : ∀ n, insideCompactly (D n) hWin

/-- The exit times and positions of a path. -/
structure Exits (D : ℕ → Window) (x : ℝ → ℂ) (I : Set ℝ) (e : ℕ → ℂ) (T : ℕ → ℝ) : Prop where
  mem : ∀ n, T n ∈ I
  before : ∀ n, ∀ t < T n, x t ∈ points (D n)
  out : ∀ n, x (T n) ∉ points (D n)
  eq : ∀ n, e n = x (T n)

theorem exit_codes (hk : flowing k) (hF : ∃ F, PlaneVersion (sd k) F) (hb : b.valid) {D : ℕ → Window} (hD : Levels D z) :
    ∀ᵐ h ∂b.law, ∃ T, Exits D (Xr k θ b z h) (Lv k θ b z h)
      (fun n => ev k θ z (D n) (D (n + 1)) (restrictField (D (n + 1)) h)) T := by
  have h1 := ae_all_iff.2 fun n => exit_code (θ := θ) hk hF hb (hD.mem n) (hD.conn n) (hD.conn (n + 1)) (hD.step n) (hD.inH (n + 1))
  filter_upwards [h1] with h h2
  choose T h3 h4 h5 h6 using h2
  exact ⟨T, h3, h4, h5, h6⟩

section Late

variable {D : ℕ → Window} {x : ℝ → ℂ} {I : Set ℝ} {e : ℕ → ℂ} {T : ℕ → ℝ}

theorem Levels.mono (hD : Levels D z) : Monotone fun n => points (D n) :=
  monotone_nat_of_le_succ fun n => subset_closure.trans (hD.step n).2

theorem exits_late (hD : Levels D z) (hP : Path z x I) (h : Exits D x I e T)
    (hn : ∀ t ∈ I, Tendsto e atTop (𝓝 (x t)) → x t ∈ ⋃ n, points (D n)) : Tendsto T atTop (late I) := by
  have hm : Monotone T := monotone_nat_of_le_succ fun n => by
    by_contra hc
    exact h.out (n + 1) (hD.mono n.le_succ (h.before n _ (not_le.1 hc)))
  intro S hS
  obtain ⟨a, ha, h1⟩ := (mem_late hP.ne).1 hS
  suffices h2 : ∃ N, a < T N by
    obtain ⟨N, hN⟩ := h2
    exact mem_map.2 (mem_atTop_sets.2 ⟨N, fun n hn => h1 ⟨h.mem n, hN.trans_le (hm hn)⟩⟩)
  by_contra! hc
  have hbd : BddAbove (range T) := ⟨a, by rintro _ ⟨n, rfl⟩; exact hc n⟩
  have h2 := tendsto_atTop_ciSup hm hbd
  set t := ⨆ n, T n
  have ht : t ∈ I := hP.oc.out (h.mem 0) ha ⟨le_ciSup hbd 0, ciSup_le hc⟩
  have h3 : Tendsto e atTop (𝓝 (x t)) := by
    rw [show e = fun n => x (T n) from funext h.eq]
    exact ((hP.cont t ht).continuousAt (hP.op.mem_nhds ht)).tendsto.comp h2
  obtain ⟨m, hm'⟩ := mem_iUnion.1 (hn t ht h3)
  obtain ⟨n, h4, h5⟩ := ((h3.eventually ((D m).isOpen.mem_nhds hm')).and (eventually_ge_atTop m)).exists
  exact h.out n (h.eq n ▸ hD.mono h5 h4)

end Late

end IGBlueprint.Lib.N43_2Fin

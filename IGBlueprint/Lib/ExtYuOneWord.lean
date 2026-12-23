import IGBlueprint.Lib.ExtYuOneRead
import IGBlueprint.Lib.N7_2FinEnds

/-!
# Words with separated marks on the right shore, on one Brownian path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM)
open IGBlueprint.Lib.N7_2Fin
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

variable {n : ℕ}

/-- The word with the marks `0, p` and the partial sums `σ` on the right shore, nothing on the left. -/
def rW (p : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) : Word :=
  ⟨[], (0, σ 0) :: List.ofFn fun i => (p i, jmp σ i)⟩

/-- Admissible positions. -/
structure Pos (p : Fin n → ℝ) : Prop where
  pos : ∀ i, 0 < p i
  mono : StrictMono p

/-- The same marks as a shape. -/
def rS (p : Fin n → ℝ) (hp : Pos p) : Shp where
  n s := s.select 0 n
  x s := match s with
    | .left => Fin.elim0
    | .right => p
  mem s i := by
    cases s
    · exact i.elim0
    · exact ray_pos (hp.pos i)
  mono s := by
    cases s
    · exact fun i => i.elim0
    · intro i j hij
      show |p i| < |p j|
      rw [abs_of_pos (hp.pos i), abs_of_pos (hp.pos j)]
      exact hp.mono hij

/-- The partial sums, zero on the left. -/
def rV (p : Fin n → ℝ) (hp : Pos p) (σ : Fin (n + 1) → ℝ) : Vals (rS p hp) := fun s =>
  match s with
  | .left => fun _ => 0
  | .right => σ

variable {p : Fin n → ℝ} {σ : Fin (n + 1) → ℝ} {k : ℝ}

theorem cum_left (p : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) (r : ℝ) : (rW p σ).cum .left r = 0 := by
  show ∑ i : Fin 0, _ = _
  simp

theorem cum_shape (hp : Pos p) (σ : Fin (n + 1) → ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    ((rS p hp).word (rV p hp σ)).cum s r = (rW p σ).cum s r := by
  cases s
  · rw [cum_left, (rS p hp).cum_eq _ _ hr]
    show (0 : ℝ) + ∑ i : Fin 0, _ = 0
    simp
  · rfl

theorem rW_legal (hp : Pos p) (hσ : ∀ j, -2 < σ j) : (rW p σ).legal := by
  have h := (rS p hp).legal (σ := rV p hp σ) (by
    intro s j; cases s
    · show (-2 : ℝ) < 0; norm_num
    · exact hσ j)
  refine ⟨?_, fun s r hr => by rw [← cum_shape hp σ s hr]; exact h.2 s r hr⟩
  have h1 := h.1
  rw [N7_1K.ordered_iff] at h1 ⊢
  exact ⟨by simp [rW], h1.2⟩

theorem chordal_shape (hk : 0 < k) (hp : Pos p) (hσ : ∀ j, -2 < σ j) :
    chordal k ((rS p hp).word (rV p hp σ)) = chordal k (rW p σ) :=
  N14_1.chordal_eq_of_cum hk ((rS p hp).ordered _) (rW_legal hp hσ).1 fun s _ hr => cum_shape hp σ s hr

theorem ae_disjoint (hk : flowing k) (hp : Pos p) (hσ : ∀ j, 0 ≤ σ j) :
    ∀ᵐ c ∂chordal k (rW p σ), Disjoint c.trace Side.right.physicalRay := by
  have h2 : ∀ j, -2 < σ j := fun j => by linarith [hσ j]
  have h := ae_avoid (rS p hp) (σ := rV p hp σ) (s := .right) ((⟨hk.1, hk.2.le⟩ : ordinary k))
    ((rS p hp).legal (σ := rV p hp σ) (by
      intro s j; cases s
      · show (-2 : ℝ) < 0; norm_num
      · exact h2 j)) fun j => by
        show avoid k ≤ σ j
        have := hσ j; have := hk.2; unfold avoid; linarith
  rwa [chordal_shape hk.1 hp h2] at h

/-! ### The force is nonnegative -/

theorem abel : ∀ {n : ℕ} (σ y : Fin (n + 1) → ℝ), (∀ j, 0 ≤ σ j) → Antitone y → (∀ j, 0 ≤ y j) →
    σ (Fin.last n) * y (Fin.last n) ≤ ∑ j, Shp.wgt σ j * y j
  | 0, σ, y, _, _, _ => by simp [Shp.wgt]
  | n + 1, σ, y, hσ, hy, h0 => by
    have ih := abel (fun j => σ j.castSucc) (fun j => y j.castSucc) (fun j => hσ _)
      (fun i j hij => hy (Fin.castSucc_le_castSucc_iff.2 hij)) fun j => h0 _
    rw [Fin.sum_univ_castSucc]
    have e1 : ∀ j : Fin (n + 1), Shp.wgt σ j.castSucc = Shp.wgt (fun j => σ j.castSucc) j := fun j => by
      refine Fin.cases rfl (fun i => ?_) j
      rfl
    have e2 : Shp.wgt σ (Fin.last (n + 1)) = σ (Fin.last (n + 1)) - σ (Fin.last n).castSucc := rfl
    rw [e2, Finset.sum_congr rfl fun j _ => by rw [e1 j]]
    have h1 : y (Fin.last (n + 1)) ≤ y (Fin.last n).castSucc := hy (Fin.le_last _)
    have h2 := mul_le_mul_of_nonneg_left h1 (hσ (Fin.last n).castSucc)
    linarith

/-! ### The run -/

/-- The mark number `j` on the right, seen from the driver. -/
def vj (a : Stage) (j : ℕ) (t : ℝ) : ℝ := a.V .right j t.toNNReal - a.W t.toNNReal

/-- What holds along almost every Brownian path. -/
structure At (k : ℝ) (p : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) (a : Stage) (f : CPath) : Prop where
  sol : Solves k (rW p σ) a f
  shore : Shore a .right
  nrm : Nrm a.path .right
  pushed : Pushed (drive k canonBM f) (fun s => ∑ j : Fin (n + 1), Shp.wgt σ j / vj a j s) (drR a)
  tk : ∀ j : Fin (n + 1), Tk (drR a) ((Fin.cons 0 p : Fin (n + 1) → ℝ) j) (vj a j)
  mk0 : Mk a .right 0 fun t : ℝ≥0 => vj a 0 t
  mono : ∀ t, Monotone fun j : Fin (n + 1) => vj a j t
  eq : ∀ (i : Fin n) (t : ℝ), vj a i.succ t = fx a (p i) t

/-- The word as a function of the Brownian path. -/
structure Run (μ : Measure CPath) (k : ℝ) (p : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) (Y : CPath → Stage)
    (G : Set CPath) : Prop where
  meas : Measurable Y
  law : stageLaw k (rW p σ) = μ.map Y
  setG : MeasurableSet G
  null : μ Gᶜ = 0
  at_ : ∀ f ∈ G, At k p σ (Y f) f

theorem len (p : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) : n + 1 = (rW p σ).right.length := by simp [rW]

theorem get_rW (p : Fin n → ℝ) (σ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (rW p σ).right.get (finCongr (len p σ) j) = ((Fin.cons 0 p : Fin (n + 1) → ℝ) j, Shp.wgt σ j) := by
  refine Fin.cases rfl (fun i => ?_) j
  show (List.ofFn fun i => (p i, jmp σ i)).get ⟨i.1, by simp⟩ = _
  simp [Shp.wgt]

theorem frc_eq (a : Stage) (t : ℝ) : frc (rW p σ).right a t = ∑ j : Fin (n + 1), Shp.wgt σ j / vj a j t := by
  unfold frc
  refine (Fintype.sum_equiv (finCongr (len p σ)) _ _ fun j => ?_).symm
  have := congrArg Prod.snd (get_rW p σ j)
  show _ = ((rW p σ).right.get (finCongr (len p σ) j)).2 / _
  rw [this]; rfl

theorem exists_run {μ : Measure CPath} (hμ : IsBrownianReal canonBM μ) (hk : flowing k) (hp : Pos p)
    (hσ : ∀ j, 0 ≤ σ j) : ∃ (Y : CPath → Stage) (G : Set CPath), Run μ k p σ Y G := by
  have hko := (⟨hk.1, hk.2.le⟩ : ordinary k)
  have hl := rW_legal hp fun j => show -2 < σ j by linarith [hσ j]
  obtain ⟨Y, G, hY, hlaw, hG, hG0, hs⟩ := strong hk.1 hl.1 hμ
  obtain ⟨r0, hr0⟩ := ExtZhan.exists_limR (l := 0) hk.1 (by
    unfold ExtZhan.lc; have := hk.1; have := hk.2
    rw [sub_nonpos, div_le_div_iff₀] <;> linarith) hμ
  have hd := ae_disjoint hk hp hσ
  have h1 := ae_shore hko hl hd
  have h2 : ∀ᵐ a ∂stageLaw k (rW p σ), Nrm a.path .right := by
    have h3 : ∀ᵐ c ∂chordal k (rW p σ), Nrm c .right := by
      filter_upwards [hd, ae_nrm hko hl] with c h4 h5 using h5 _ h4
    exact ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hl.1) h3
  change stageLaw k (rW p σ) = μ.map Y at hlaw
  rw [hlaw] at h1 h2
  have h : ∀ᵐ f ∂μ, f ∈ G ∧ At k p σ (Y f) f := by
    filter_upwards [ae_of_ae_map hY.aemeasurable h1, ae_of_ae_map hY.aemeasurable h2,
      hr0.ae, measure_eq_zero_iff_ae_notMem.1 hG0] with f ⟨h3, h4, h5⟩ h6 h7 h8
    have hfG : f ∈ G := by simpa using h8
    refine ⟨hfG, ?_⟩
    have hsol := hs f hfG
    have hlim := hr0.good f
    rw [h7, mul_zero, add_zero] at hlim
    have hx : ∀ j, 0 ≤ (rW p σ).xR j := fun j => by
      have hj := congrArg Prod.fst (get_rW p σ ((finCongr (len p σ)).symm j))
      rw [Equiv.apply_symm_apply] at hj
      show 0 ≤ ((rW p σ).right.get j).1
      rw [hj]
      show 0 ≤ (Fin.cons 0 p : Fin (n + 1) → ℝ) ((finCongr (len p σ)).symm j)
      generalize (finCongr (len p σ)).symm j = i
      exact Fin.cases (motive := fun i => 0 ≤ (Fin.cons 0 p : Fin (n + 1) → ℝ) i) le_rfl
        (fun i => (hp.pos i).le) i
    have hmon : ∀ t, Monotone fun j => vm (rW p σ).right (Y f) j t := fun t i j hij =>
      sub_le_sub_right ((hsol.isSLEPathUpTo le_rfl).monotone_vR
        (by rw [h3.top]; exact ENNReal.coe_lt_top) hij) _
    have hmon' : ∀ t, Monotone fun j : Fin (n + 1) => vj (Y f) j t := fun t i j hij =>
      hmon t (show finCongr (len p σ) i ≤ finCongr (len p σ) j from hij)
    obtain ⟨T1, T2⟩ := tracks (r := (rW p σ).right) hsol h3.cont h5.2 h3.top (fun t ht hpos hm => by
      rw [frc_eq]
      have hpos' : ∀ j : Fin (n + 1), 0 < vj (Y f) j t := fun j => hpos (finCongr (len p σ) j)
      have := abel σ (fun j => 1 / vj (Y f) j t) hσ (fun i j hij =>
        one_div_le_one_div_of_le (hpos' i) (hmon' t hij)) fun j => (one_div_pos.2 (hpos' j)).le
      refine (mul_nonneg (hσ _) (one_div_pos.2 (hpos' _)).le).trans (this.trans (le_of_eq ?_))
      exact Finset.sum_congr rfl fun j _ => by ring) hx hlim
    refine ⟨hsol, h3, h6, ?_, fun j => ?_, ?_, hmon', fun i t => ?_⟩
    · have e : frc (rW p σ).right (Y f) = fun s => ∑ j : Fin (n + 1), Shp.wgt σ j / vj (Y f) j s :=
        funext fun s => frc_eq _ _
      rw [← e]; exact T1
    · have := (T2 (finCongr (len p σ) j)).1
      have hj := congrArg Prod.fst (get_rW p σ j)
      rw [show (Fin.cons 0 p : Fin (n + 1) → ℝ) j = (rW p σ).xR (finCongr (len p σ) j) from hj.symm]
      exact this
    · have := mk_right h3 h4 (finCongr (len p σ) 0)
      have e : (fun t : ℝ≥0 => vj (Y f) 0 t) = fun t : ℝ≥0 =>
          (Y f).toDrive.right (rW p σ) (finCongr (len p σ) 0) t - (Y f).W t := funext fun t => by
        show (Y f).V .right 0 (t : ℝ).toNNReal - (Y f).W (t : ℝ).toNNReal = _
        rw [Real.toNNReal_coe]; rfl
      rw [e]; exact this
    · have h9 := mk_right h3 h4 (finCongr (len p σ) i.succ)
      have hj : (rW p σ).xR (finCongr (len p σ) i.succ) = p i := congrArg Prod.fst (get_rW p σ i.succ)
      rw [hj] at h9
      exact h9.eq (ray_pos (hp.pos i)) t.toNNReal
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Y, Nᶜ, hY, hlaw, hNm.compl, by rwa [compl_compl], fun f hf => ?_⟩
  by_contra h'
  exact hf (hN fun h'' => h' h''.2)

/-- Means over the chord law. -/
theorem Run.mean {μ : Measure CPath} {Y : CPath → Stage} {G : Set CPath} (h : Run μ k p σ Y G)
    (hk : 0 < k) (hl : (rW p σ).legal) {φ : Curve → ℝ} (hφ : AEMeasurable φ (chordal k (rW p σ))) :
    ∫ c, φ c ∂chordal k (rW p σ) = ∫ f, φ (Y f).path ∂μ := by
  have h1 := PathMeasurable.aemeasurable_path hk hl.1
  have h2 : chordal k (rW p σ) = μ.map fun f => (Y f).path := by
    unfold chordal
    rw [h.law] at h1 ⊢
    exact AEMeasurable.map_map_of_aemeasurable h1 h.meas.aemeasurable
  rw [h2] at hφ ⊢
  refine integral_map ?_ hφ.aestronglyMeasurable
  rw [h.law] at h1
  exact h1.comp_measurable h.meas

theorem Run.ae {μ : Measure CPath} {Y : CPath → Stage} {G : Set CPath} (h : Run μ k p σ Y G) :
    ∀ᵐ f ∂μ, f ∈ G := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h.null] with f hf
  simpa using hf

end IGBlueprint.Lib.ExtYuOne

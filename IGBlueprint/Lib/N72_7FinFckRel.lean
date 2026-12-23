import IGBlueprint.Lib.N72_7FinFtuDefs
import IGBlueprint.Lib.N42_1FinNull
import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N37_3Kill
import InteractingSLE.Spec.Supplement.GW4IdentHull

/-!
# Node 72.7, the foot, `TestStep` and `ReadStep`: the clock lemma

`Mt e κ T p A σ`: the path `p` on `[0, T]` is the stage `A` (whole life) in the clock `σ`, seen through `mv e κ`. Instead of the differential equation of the clock
we use that `A` and `σ` are determined by `p` (`Mt.unique`): the hulls of `A` are the fillings of the image of `p`, and the clock is their capacity.
`Mt.stop`: a matched path is matched up to each earlier time. `mt_of_mat`: `Mat` gives `Mt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Fck

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_7Fin.Fot.Tu
open IGBlueprint.Lib.N42_1Fin (Reg StrandOK cutStage)
open IGBlueprint.RootData (stopped)

/-- The stage without its marks. -/
def bare (a : Stage) : Stage := ⟨⟨a.W, fun _ _ _ => 0, a.life⟩, a.η⟩

theorem reg_bare {w : Word} {a : Stage} (h : Reg w a) : Reg Word.bare (bare a) :=
  ⟨⟨h.fr.1, fun _ _ => continuous_const, fun _ _ _ => rfl, fun t ht => ⟨(h.fr.2.2.2 t ht).1, fun _ _ => rfl⟩⟩, h.gen, h.zero,
    fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩, h.inj⟩

theorem reg_stop {A : Stage} (h : Reg Word.bare A) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ A.life) : Reg Word.bare (stopped A t) := by
  refine ⟨N37_3Kl.frozen_stopped h.fr t, N37_3Kl.generated_stopped h.gen h.fr.1 ht, ?_, fun _ _ => ⟨fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
  · show A.W (min t 0) = 0
    rw [min_eq_right (zero_le : (0 : ℝ≥0) ≤ t), h.zero]
  · intro s hs u hu e
    have hs' : s ≤ t := ENNReal.coe_le_coe.1 hs
    have hu' : u ≤ t := ENNReal.coe_le_coe.1 hu
    have e' : A.η (min t s) = A.η (min t u) := e
    rw [min_eq_right hs', min_eq_right hu'] at e'
    exact h.inj ((ENNReal.coe_le_coe.2 hs').trans ht) ((ENNReal.coe_le_coe.2 hu').trans ht) e'

/-- **The path `p` is the stage `A` in the clock `σ`.** -/
structure Mt (e κ : ℝ) (T : ℝ≥0) (p : ℝ≥0 → ℂ) (A : Stage) (σ : ℝ≥0 → ℝ≥0) : Prop where
  pe : 0 < e
  pk : 0 < κ
  reg : Reg Word.bare A
  cont : Continuous σ
  zero : σ 0 = 0
  mono : StrictMonoOn σ (Icc 0 T)
  stop : ∀ t, σ t = σ (min t T)
  life : A.life = σ T
  eqn : ∀ t ≤ T, A.η (σ t) * (e + κ * p t) = e * (κ * p t)

variable {e κ : ℝ} {T : ℝ≥0} {p q : ℝ≥0 → ℂ} {A B : Stage} {σ τ : ℝ≥0 → ℝ≥0}

theorem Mt.monot (h : Mt e κ T p A σ) : Monotone σ := fun s t hst => by
  rw [h.stop s, h.stop t]
  exact h.mono.monotoneOn ⟨bot_le, min_le_right _ _⟩ ⟨bot_le, min_le_right _ _⟩ (min_le_min_right _ hst)

theorem Mt.le (h : Mt e κ T p A σ) (t : ℝ≥0) : (σ t : ℝ≥0∞) ≤ A.life := by
  rw [h.life, h.stop t]
  exact ENNReal.coe_le_coe.2 (h.monot (min_le_right _ _))

theorem Mt.congr (h : Mt e κ T p A σ) (hq : ∀ t ≤ T, q t = p t) : Mt e κ T q A σ :=
  ⟨h.pe, h.pk, h.reg, h.cont, h.zero, h.mono, h.stop, h.life, fun t ht => by rw [hq t ht]; exact h.eqn t ht⟩

theorem Mt.den (h : Mt e κ T p A σ) {t : ℝ≥0} (ht : t ≤ T) : (e : ℂ) + κ * p t ≠ 0 := fun h0 => by
  have h1 := h.eqn t ht
  rw [h0, mul_zero] at h1
  have he : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pe.ne'
  have h2 : (κ : ℂ) * p t = 0 := (mul_eq_zero.1 h1.symm).resolve_left he
  rw [h2, add_zero] at h0
  exact he h0

/-- **Up to an earlier time.** -/
theorem Mt.cut (h : Mt e κ T p A σ) {s : ℝ≥0} (hs : s ≤ T) : Mt e κ s p (stopped A (σ s)) fun t => σ (min t s) := by
  refine ⟨h.pe, h.pk, reg_stop h.reg (h.le s), h.cont.comp (continuous_id.min continuous_const), ?_, ?_, fun t => ?_, ?_, fun t ht => ?_⟩
  · show σ (min 0 s) = 0
    rw [min_eq_left (zero_le : (0 : ℝ≥0) ≤ s), h.zero]
  · intro t ht u hu htu
    show σ (min t s) < σ (min u s)
    rw [min_eq_left ht.2, min_eq_left hu.2]
    exact h.mono ⟨bot_le, ht.2.trans hs⟩ ⟨bot_le, hu.2.trans hs⟩ htu
  · show σ (min t s) = σ (min (min t s) s)
    rw [min_assoc, min_self]
  · show ((σ s : ℝ≥0) : ℝ≥0∞) = σ (min s s)
    rw [min_self]
  · show A.η (min (σ s) (σ (min t s))) * _ = _
    rw [min_eq_left ht, min_eq_right (h.monot ht)]
    exact h.eqn t (ht.trans hs)

/-! ### The path determines the stage and the clock -/

theorem Mt.onto (h : Mt e κ T p A σ) (t : ℝ≥0) : σ '' Icc 0 t = Icc 0 (σ t) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨bot_le, h.monot hs.2⟩
  · have h1 := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) h.cont.continuousOn
    rwa [h.zero] at h1

/-- The trace of the stage is the image of the path. -/
theorem Mt.track (h : Mt e κ T p A σ) {t : ℝ≥0} (ht : t ≤ T) :
    A.η '' Icc 0 (σ t) = (fun u => (e : ℂ) * (κ * p u) / (e + κ * p u)) '' Icc 0 t := by
  rw [← h.onto t, image_image]
  refine image_congr fun u hu => ?_
  rw [eq_div_iff (h.den (hu.2.trans ht))]
  exact h.eqn u (hu.2.trans ht)

theorem Mt.clock_lt (h : Mt e κ T p A σ) (h' : Mt e κ T p B τ) {t : ℝ≥0} (ht : t < T) : σ t = τ t := by
  have hA : ((σ t : ℝ≥0) : ℝ≥0∞) < A.life := by
    rw [h.life]; exact ENNReal.coe_lt_coe.2 (h.mono ⟨bot_le, ht.le⟩ ⟨bot_le, le_rfl⟩ ht)
  have hB : ((τ t : ℝ≥0) : ℝ≥0∞) < B.life := by
    rw [h'.life]; exact ENNReal.coe_lt_coe.2 (h'.mono ⟨bot_le, ht.le⟩ ⟨bot_le, le_rfl⟩ ht)
  have cA : Continuous fun u : ℝ => A.W u.toNNReal := h.reg.fr.1.comp continuous_real_toNNReal
  have cB : Continuous fun u : ℝ => B.W u.toNNReal := h'.reg.fr.1.comp continuous_real_toNNReal
  have h1 : QuantumZipper.fwdHull (fun u : ℝ => A.W u.toNNReal) (σ t) = QuantumZipper.fwdHull (fun u : ℝ => B.W u.toNNReal) (τ t) := by
    rw [InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace h.reg.gen.1 hA,
      InteractingSLE.Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace h'.reg.gen.1 hB, h.track ht.le, h'.track ht.le]
  have h2 := InteractingSLE.HPHull.hcap_congr (A := ⟨_, InteractingSLE.isHPHull_fwdHull cA (σ t).2⟩) (B := ⟨_, InteractingSLE.isHPHull_fwdHull cB (τ t).2⟩) h1
  rw [InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq cA (σ t).2, InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq cB (τ t).2] at h2
  exact NNReal.eq (mul_left_cancel₀ (two_ne_zero (α := ℝ)) h2)

theorem Mt.clock (h : Mt e κ T p A σ) (h' : Mt e κ T p B τ) : σ = τ := by
  have h1 : EqOn σ τ (Icc 0 T) := by
    rcases (bot_le : (0 : ℝ≥0) ≤ T).eq_or_lt with h0 | h0
    · intro t ht
      have h2 : t = 0 := le_antisymm (ht.2.trans h0.symm.le) bot_le
      rw [h2, h.zero, h'.zero]
    · have h2 : EqOn σ τ (Iio T) := fun t ht => h.clock_lt h' ht
      intro t ht
      refine h2.closure h.cont h'.cont ?_
      have h3 : (Iio T).Nonempty := ⟨0, h0⟩
      rw [closure_Iio' h3]
      exact ht.2
  funext t
  rw [h.stop, h'.stop]
  exact h1 ⟨bot_le, min_le_right _ _⟩

theorem bare_V {A : Stage} (h : Reg Word.bare A) : A.V = fun _ _ _ => 0 := by
  funext s i
  refine h.fr.2.2.1 s i ?_
  cases s <;> exact Nat.zero_le _

/-- **The path determines the stage.** -/
theorem Mt.unique (h : Mt e κ T p A σ) (h' : Mt e κ T p B τ) : A = B ∧ σ = τ := by
  have hc := h.clock h'
  subst hc
  refine ⟨?_, rfl⟩
  have hl : A.life = B.life := h.life.trans h'.life.symm
  have h1 : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ A.life → A.η s = B.η s := fun s hs => by
    rw [h.life] at hs
    have h2 : s ∈ σ '' Icc 0 T := by rw [h.onto T]; exact ⟨bot_le, ENNReal.coe_le_coe.1 hs⟩
    obtain ⟨t, ht, rfl⟩ := h2
    exact mul_right_cancel₀ (h.den ht.2) ((h.eqn t ht.2).trans (h'.eqn t ht.2).symm)
  have hle : ((A.life.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ A.life := ENNReal.coe_toNNReal_le_self
  have hη : A.η = B.η := by
    funext t
    rcases le_total (t : ℝ≥0∞) A.life with ht | ht
    · exact h1 t ht
    · rw [h.reg.gen.2.2.1 t ht, h'.reg.gen.2.2.1 t (hl ▸ ht), ← hl]
      exact h1 _ hle
  have hW0 := N4_5CapacityRead.driver_eq_before_end h.reg.gen h'.reg.gen h.reg.fr.1 h'.reg.fr.1 h.reg.zero h'.reg.zero hl fun s hs => h1 s (le_of_lt hs)
  have hW1 : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ A.life → A.W s = B.W s := fun s hs => by
    rcases (bot_le : (0 : ℝ≥0) ≤ s).eq_or_lt with h0 | h0
    · rw [← h0]; exact h.reg.zero.trans h'.reg.zero.symm
    · exact N42_1Fin.eq_upto h.reg.fr.1 h'.reg.fr.1 (fun u hu => hW0 hu) h0 hs
  have hW : A.W = B.W := by
    funext t
    rcases le_total (t : ℝ≥0∞) A.life with ht | ht
    · exact hW1 t ht
    · rw [(h.reg.fr.2.2.2 t ht).1, (h'.reg.fr.2.2.2 t (hl ▸ ht)).1, ← hl]
      exact hW1 _ hle
  have hV : A.V = B.V := (bare_V h.reg).trans (bare_V h'.reg).symm
  obtain ⟨⟨W, V, l⟩, η⟩ := A
  obtain ⟨⟨W', V', l'⟩, η'⟩ := B
  simp only at hW hV hl hη
  subst hW hV hl hη
  rfl

/-! ### From `Mat` -/

theorem eqn_of_pt {z y : ℂ} (h : pt z = mv e κ (pt y)) : z * (e + κ * y) = e * (κ * y) := by
  have h1 : mv e κ (pt y) = if (κ : ℂ) * y = -e then pole else pt (e * (κ * y) / (e + κ * y)) := by
    show targetMap e (dilation κ (pt y)) = _
    rfl
  rw [h1] at h
  split_ifs at h with h2
  · exact absurd h (OnePoint.coe_ne_infty z)
  · have h3 : (e : ℂ) + κ * y ≠ 0 := fun h0 => h2 (by linear_combination h0)
    rw [OnePoint.coe_injective h, div_mul_cancel₀ _ h3]

/-- **The matched strands give a matched path.** -/
theorem mt_of_mat {w : Word} {a a' : Stage} {T T' : ℝ≥0} (he : 0 < e) (hκ : 0 < κ) (h : Reg w a) (hT : (T : ℝ≥0∞) ≤ a.life)
    (hm : Mat e κ a a' T T') : ∃ σ, Mt e κ T' a'.η (stopped (bare a) T) σ ∧ σ T' = T := by
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := hm
  have hle : ∀ t ≤ T', σ t ≤ T := fun t ht => h4 ▸ h2.monotoneOn ⟨bot_le, ht⟩ ⟨bot_le, le_rfl⟩ ht
  refine ⟨fun t => σ (min t T'), ⟨he, hκ, reg_stop (reg_bare h) hT, ?_, ?_, ?_, fun t => ?_, ?_, fun t ht => ?_⟩, ?_⟩
  · exact h1.comp_continuous (continuous_id.min continuous_const) fun t => ⟨bot_le, min_le_right _ _⟩
  · show σ (min 0 T') = 0
    rw [min_eq_left (zero_le : (0 : ℝ≥0) ≤ T'), h3]
  · intro t ht u hu htu
    show σ (min t T') < σ (min u T')
    rw [min_eq_left ht.2, min_eq_left hu.2]
    exact h2 ht hu htu
  · show σ (min t T') = σ (min (min t T') T')
    rw [min_assoc, min_self]
  · show ((T : ℝ≥0) : ℝ≥0∞) = σ (min T' T')
    rw [min_self, h4]
  · show a.η (min T (σ (min t T'))) * _ = _
    rw [min_eq_left ht, min_eq_right (hle t ht)]
    exact eqn_of_pt (h5 t ⟨bot_le, ht⟩)
  · show σ (min T' T') = T
    rw [min_self, h4]

end IGBlueprint.Lib.N72_7Fin.Fot.Fck

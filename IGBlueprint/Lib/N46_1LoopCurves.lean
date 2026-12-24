import IGBlueprint.Lib.N46_1LoopWalls
import IGBlueprint.Lib.N27_5PlainRead

/-! Node 46.1, the two arms of the loop on plain variables: each runs inside the sector and then forward on its
wall, so their exponentials are simple and meet in increasing order; hence there is a first common point, and
the two curves up to it are simple with no other common point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib.N29_1

/-- An arm of the loop: simple, first inside the sector `V`, then forward on the wall `h`. -/
structure ArmOn (V : Set ℂ) (h : ℝ → ℂ) (α : ℝ → ℂ) : Prop where
  cont : Continuous α
  inj : InjOn α (Ici 0)
  stick : ∃ T : ℝ, 0 < T ∧ (∀ t ∈ Ico (0 : ℝ) T, α t ∈ V) ∧
    ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ ∀ t ≥ T, α t = h (σ t)

namespace TwoWalls

variable {f g : ℝ → ℂ} (w : TwoWalls f g)
include w

theorem open_sector : IsOpen (upSet f ∩ downSet g) := w.hf.sides'.1.inter w.hg.sides'.2.1

/-- A point of the open sector is the only point of the closed sector with its exponential. -/
theorem unique {z y : ℂ} (hz : z ∈ upSet f ∩ downSet g) (hy : y ∈ closure (upSet f ∩ downSet g))
    (h : Complex.exp z = Complex.exp y) : z = y := by
  have hc : Complex.exp (y - z) = 1 := by
    rw [Complex.exp_sub, ← h, div_self (Complex.exp_ne_zero _)]
  have o : IsOpen ((fun x : ℂ => x - (y - z)) ⁻¹' (upSet f ∩ downSet g)) :=
    w.open_sector.preimage (by fun_prop)
  have my : y ∈ (fun x : ℂ => x - (y - z)) ⁻¹' (upSet f ∩ downSet g) := by
    show y - (y - z) ∈ upSet f ∩ downSet g
    rwa [sub_sub_cancel]
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hy _ o my
  have e : Complex.exp (x - (y - z)) = Complex.exp x := by
    rw [Complex.exp_sub, hc, div_one]
  have e2 := w.inj hx1 hx2 e
  have : y - z = 0 := by linear_combination -e2
  exact (sub_eq_zero.1 this).symm

variable {h : ℝ → ℂ} {α : ℝ → ℂ}

theorem arm_closed (A : ArmOn (upSet f ∩ downSet g) h α) (hr : range h ⊆ closure (upSet f ∩ downSet g))
    {t : ℝ} (ht : 0 ≤ t) : α t ∈ closure (upSet f ∩ downSet g) := by
  obtain ⟨T, -, hin, σ, -, hσ⟩ := A.stick
  by_cases h1 : t < T
  · exact subset_closure (hin t ⟨ht, h1⟩)
  · rw [hσ t (not_lt.1 h1)]
    exact hr (mem_range_self _)

theorem arm_exp_inj (A : ArmOn (upSet f ∩ downSet g) h α)
    (hr : range h ⊆ closure (upSet f ∩ downSet g))
    (hh : ∀ s t : ℝ, Complex.exp (h s) = Complex.exp (h t) → s = t) :
    InjOn (fun t => Complex.exp (α t)) (Ici 0) := by
  intro s hs t ht e
  have cs := w.arm_closed A hr hs
  have ct := w.arm_closed A hr ht
  obtain ⟨T, -, hin, σ, -, hσ⟩ := A.stick
  by_cases h1 : α s ∈ upSet f ∩ downSet g
  · exact A.inj hs ht (w.unique h1 ct e)
  by_cases h2 : α t ∈ upSet f ∩ downSet g
  · exact A.inj hs ht (w.unique h2 cs e.symm).symm
  have Ts : T ≤ s := not_lt.1 fun c => h1 (hin s ⟨hs, c⟩)
  have Tt : T ≤ t := not_lt.1 fun c => h2 (hin t ⟨ht, c⟩)
  refine A.inj hs ht ?_
  simp only at e
  rw [hσ s Ts, hσ t Tt] at e ⊢
  rw [hh _ _ e]

/-- The meetings of the two arms, away from their common start, come in increasing order. -/
theorem arms_chain {β : ℝ → ℂ} (A : ArmOn (upSet f ∩ downSet g) f α)
    (B : ArmOn (upSet f ∩ downSet g) g β)
    (h0 : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → α s = β t → s = 0 ∧ t = 0) :
    ∃ T : ℝ, 0 < T ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ¬(s = 0 ∧ t = 0) → Complex.exp (α s) = Complex.exp (β t) →
        T ≤ s ∧ T ≤ t ∧ α s = β t + (turn : ℂ) * I) ∧
      (∀ s t s' t' : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ s' → 0 ≤ t' → ¬(s = 0 ∧ t = 0) → ¬(s' = 0 ∧ t' = 0) →
        Complex.exp (α s) = Complex.exp (β t) → Complex.exp (α s') = Complex.exp (β t') →
        s < s' → t < t') := by
  have cα := fun {t : ℝ} (ht : 0 ≤ t) => w.arm_closed A w.range_f_closure ht
  have cβ := fun {t : ℝ} (ht : 0 ≤ t) => w.arm_closed B w.range_g_closure ht
  obtain ⟨Ta, Ta0, ina, σ, σm, hσ⟩ := A.stick
  obtain ⟨Tb, Tb0, inb, τ, τm, hτ⟩ := B.stick
  have key : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ¬(s = 0 ∧ t = 0) → Complex.exp (α s) = Complex.exp (β t) →
      Ta ≤ s ∧ Tb ≤ t ∧ f (σ s) = sh g (τ t) := by
    intro s t hs ht nz e
    have h1 : α s ∉ upSet f ∩ downSet g := fun m =>
      nz (h0 s t hs ht (w.unique m (cβ ht) e))
    have h2 : β t ∉ upSet f ∩ downSet g := fun m =>
      nz (h0 s t hs ht (w.unique m (cα hs) e.symm).symm)
    have Ts : Ta ≤ s := not_lt.1 fun c => h1 (ina s ⟨hs, c⟩)
    have Tt : Tb ≤ t := not_lt.1 fun c => h2 (inb t ⟨ht, c⟩)
    rw [hσ s Ts, hτ t Tt] at e
    exact ⟨Ts, Tt, w.meet e⟩
  refine ⟨min Ta Tb, lt_min Ta0 Tb0, fun s t hs ht nz e => ?_,
    fun s t s' t' hs ht hs' ht' nz nz' e e' hlt => ?_⟩
  · obtain ⟨Ts, Tt, m⟩ := key s t hs ht nz e
    refine ⟨(min_le_left _ _).trans Ts, (min_le_right _ _).trans Tt, ?_⟩
    rw [hσ s Ts, hτ t Tt]
    exact m
  · obtain ⟨Ts, Tt, m⟩ := key s t hs ht nz e
    obtain ⟨Ts', Tt', m'⟩ := key s' t' hs' ht' nz' e'
    have p : σ s < σ s' := by
      refine lt_of_le_of_ne (σm Ts Ts' hlt.le) fun c => ?_
      have : α s = α s' := by rw [hσ s Ts, hσ s' Ts', c]
      exact hlt.ne (A.inj hs hs' this)
    have q := w.order m m' p
    by_contra c
    exact absurd q (not_lt.2 (τm Tt' Tt (not_lt.1 c)))

end TwoWalls

/-! ### The curves on the unit interval -/

/-- The exponential of an arm, run on the unit interval, ending at `∞`. -/
def armF (α : ℝ → ℂ) (x : ℝ) : Sph := if x < 1 then pt (Complex.exp (α (x / (1 - x)))) else pole

theorem armF_lt {α : ℝ → ℂ} {x : ℝ} (h : x < 1) : armF α x = pt (Complex.exp (α (x / (1 - x)))) := if_pos h

theorem armF_one (α : ℝ → ℂ) : armF α 1 = pole := if_neg (lt_irrefl _)

theorem armF_zero (α : ℝ → ℂ) : armF α 0 = pt (Complex.exp (α 0)) := by
  rw [armF_lt one_pos, zero_div]

theorem pt_ne_pole' (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem pt_inj {z y : ℂ} (h : pt z = pt y) : z = y := OnePoint.coe_injective h

theorem armF_ne_pole {α : ℝ → ℂ} {x : ℝ} (h : x < 1) : armF α x ≠ pole := by
  rw [armF_lt h]; exact pt_ne_pole' _

theorem lt_one_of_armF {α : ℝ → ℂ} {x : ℝ} (hx : x ≤ 1) (h : armF α x ≠ pole) : x < 1 := by
  refine lt_of_le_of_ne hx fun c => h ?_
  rw [c, armF_one]

theorem clock_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 ≤ x / (1 - x) := div_nonneg h0 (by linarith)

theorem clock_lt {x y : ℝ} (hx : x < 1) (hy : y < 1) (h : x < y) : x / (1 - x) < y / (1 - y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem clock_inj {x y : ℝ} (hx : x < 1) (hy : y < 1) (h : x / (1 - x) = y / (1 - y)) : x = y := by
  rcases lt_trichotomy x y with c | c | c
  · exact absurd h (clock_lt hx hy c).ne
  · exact c
  · exact absurd h (clock_lt hy hx c).ne'

theorem tendsto_clock : Tendsto (fun s : ℝ => s / (1 - s)) (𝓝[<] 1) atTop := by
  have hn : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_const.sub continuous_id).tendsto (1 : ℝ) (f := fun s : ℝ => 1 - s))
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
      exact sub_pos.2 hs
  have hinv := tendsto_inv_nhdsGT_zero.comp hn
  exact (tendsto_id.mono_left nhdsWithin_le_nhds).pos_mul_atTop one_pos hinv

/-- A function on the unit interval which is continuous before `1` and has its value at `1` as a limit. -/
theorem continuousOn_unit {F : ℝ → Sph} {G : ℝ → Sph} (e : ∀ x < 1, F x = G x)
    (hG : ∀ x < 1, ContinuousAt G x) (h1 : Tendsto G (𝓝[<] 1) (𝓝 (F 1))) :
    ContinuousOn F unitInterval := by
  intro t ht
  rcases ht.2.lt_or_eq with h | rfl
  · refine ContinuousAt.continuousWithinAt ?_
    refine (hG t h).congr ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    exact (e s hs).symm
  · have h2 : ContinuousWithinAt F (Iio 1) 1 := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
      exact (e s hs).symm
    have h3 : ContinuousWithinAt F (Iic 1) 1 := by
      rw [← Iio_insert]
      exact h2.insert
    exact h3.mono fun s hs => hs.2

theorem armF_cont {α : ℝ → ℂ} (hc : Continuous α) (hi : Tendsto (Complex.re ∘ α) atTop atTop) :
    ContinuousOn (armF α) unitInterval := by
  refine continuousOn_unit (G := fun x => pt (Complex.exp (α (x / (1 - x))))) (fun x hx => armF_lt hx)
    (fun x hx => ?_) ?_
  · have h0 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx).ne'
    have c : ContinuousAt (fun s : ℝ => Complex.exp (α (s / (1 - s)))) x :=
      (Complex.continuous_exp.comp hc).continuousAt.comp
        (continuousAt_id.div (continuousAt_const.sub continuousAt_id) h0)
    exact OnePoint.continuous_coe.continuousAt.comp c
  · rw [armF_one]
    have n : Tendsto (fun s : ℝ => ‖Complex.exp (α (s / (1 - s)))‖) (𝓝[<] 1) atTop := by
      simp only [Complex.norm_exp]
      exact Real.tendsto_exp_atTop.comp (hi.comp tendsto_clock)
    have m : Tendsto (fun s : ℝ => Complex.exp (α (s / (1 - s)))) (𝓝[<] 1) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_norm_atTop_iff_cobounded.1 n
    exact OnePoint.tendsto_coe_infty.comp m

theorem armF_injOn {α : ℝ → ℂ} (h : InjOn (fun t => Complex.exp (α t)) (Ici 0)) :
    InjOn (armF α) unitInterval := by
  intro x hx y hy e
  by_cases h1 : x < 1
  · have h2 : y < 1 := lt_one_of_armF hy.2 (e ▸ armF_ne_pole h1)
    rw [armF_lt h1, armF_lt h2] at e
    exact clock_inj h1 h2 (h (clock_nonneg hx.1 h1) (clock_nonneg hy.1 h2) (pt_inj e))
  · have ex : x = 1 := le_antisymm hx.2 (not_lt.1 h1)
    rw [ex, armF_one] at e
    have : ¬ y < 1 := fun c => armF_ne_pole c e.symm
    rw [ex, le_antisymm hy.2 (not_lt.1 this)]

/-! ### Reading a curve with its own clock -/

theorem ofFun_congr {F G : ℝ → Sph} (h : EqOn F G unitInterval) : Curve.ofFun F = Curve.ofFun G := by
  unfold Curve.ofFun
  congr 2
  funext p
  exact propext (forall_congr' fun u => by rw [h u.2])

theorem run_reparam {F G : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval)
    (e : EqOn G F unitInterval) :
    ∃ φ : unitInterval ≃o unitInterval, ∀ t : unitInterval, (Curve.ofFun G).run t = F (φ t) := by
  rw [ofFun_congr e]
  exact IGBlueprint.Lib.N27_5.run_param hF hi

theorem iso_zero (φ : unitInterval ≃o unitInterval) : (φ ⟨0, by simp⟩ : ℝ) = 0 := by
  obtain ⟨y, hy⟩ := φ.surjective ⟨0, by simp⟩
  have h1 : φ ⟨0, by simp⟩ ≤ φ y := φ.monotone (show (0 : ℝ) ≤ (y : ℝ) from y.2.1)
  rw [hy] at h1
  exact le_antisymm (show (φ ⟨0, by simp⟩ : ℝ) ≤ 0 from h1) (φ _).2.1

theorem iso_one (φ : unitInterval ≃o unitInterval) : (φ ⟨1, by simp⟩ : ℝ) = 1 := by
  obtain ⟨y, hy⟩ := φ.surjective ⟨1, by simp⟩
  have h1 : φ y ≤ φ ⟨1, by simp⟩ := φ.monotone (show (y : ℝ) ≤ 1 from y.2.2)
  rw [hy] at h1
  exact le_antisymm (φ _).2.2 (show (1 : ℝ) ≤ (φ ⟨1, by simp⟩ : ℝ) from h1)

/-- The piece of a curve up to the time at which it is at `F x0`. -/
theorem part_facts {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval)
    (c : Curve) (χ : unitInterval ≃o unitInterval) (hc : ∀ t : unitInterval, c.run t = F (χ t))
    {x0 : ℝ} (h0 : 0 < x0) (h1 : x0 ≤ 1) (q : unitInterval) (hq : (χ q : ℝ) = x0) :
    (c.part 0 q).Simple ∧ (c.part 0 q).trace = F '' Icc 0 x0 ∧ (c.part 0 q).finish = F x0 := by
  have q0 : (0 : ℝ) < q := by
    refine lt_of_le_of_ne q.2.1 fun e => ?_
    have : q = ⟨0, by simp⟩ := Subtype.ext e.symm
    rw [this, iso_zero] at hq
    exact h0.ne hq
  have mem : ∀ s ∈ unitInterval, (q : ℝ) * s ∈ unitInterval := fun s hs =>
    ⟨mul_nonneg q.2.1 hs.1, mul_le_one₀ q.2.2 hs.1 hs.2⟩
  set G : ℝ → Sph := fun s => F (χ (projIcc 0 1 zero_le_one ((q : ℝ) * s))) with hG
  have Gs : ∀ s (hs : s ∈ unitInterval), G s = F (χ ⟨(q : ℝ) * s, mem s hs⟩) := by
    intro s hs
    simp only [hG, projIcc_of_mem zero_le_one (mem s hs)]
  have Gc : ContinuousOn G unitInterval := by
    refine hF.comp (Continuous.continuousOn ?_) fun s _ => (χ _).2
    exact continuous_subtype_val.comp
      (χ.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id)))
  have Gi : InjOn G unitInterval := by
    intro s hs t ht e
    rw [Gs s hs, Gs t ht] at e
    have e1 := hi (χ _).2 (χ _).2 e
    have e2 := congrArg Subtype.val (χ.injective (Subtype.ext e1))
    exact mul_left_cancel₀ q0.ne' e2
  have pe : EqOn (fun s => c.run (0 + ((q : ℝ) - 0) * s)) G unitInterval := by
    intro s hs
    show c.run (0 + ((q : ℝ) - 0) * s) = G s
    rw [zero_add, sub_zero, Gs s hs]
    exact hc ⟨_, mem s hs⟩
  obtain ⟨ρ, hρ⟩ := run_reparam Gc Gi pe
  change ∀ t : unitInterval, (c.part 0 q).run t = G (ρ t) at hρ
  refine ⟨?_, ?_, ?_⟩
  · intro s hs t ht e
    rw [hρ ⟨s, hs⟩, hρ ⟨t, ht⟩] at e
    have := ρ.injective (Subtype.ext (Gi (ρ _).2 (ρ _).2 e))
    exact congrArg Subtype.val this
  · refine Subset.antisymm ?_ ?_
    · rintro y ⟨s, hs, rfl⟩
      rw [hρ ⟨s, hs⟩, Gs _ (ρ _).2]
      refine ⟨_, ⟨(χ _).2.1, ?_⟩, rfl⟩
      rw [← hq]
      exact χ.monotone (show (q : ℝ) * (ρ ⟨s, hs⟩ : ℝ) ≤ (q : ℝ) from
        mul_le_of_le_one_right q.2.1 (ρ _).2.2)
    · rintro y ⟨x, hx, rfl⟩
      have xI : x ∈ unitInterval := ⟨hx.1, hx.2.trans h1⟩
      set t := χ.symm ⟨x, xI⟩ with ht
      have tq : t ≤ q := by
        rw [ht, χ.symm_apply_le]
        exact show x ≤ (χ q : ℝ) from hq ▸ hx.2
      have sI : (t : ℝ) / q ∈ unitInterval :=
        ⟨div_nonneg t.2.1 q.2.1, (div_le_one q0).2 tq⟩
      obtain ⟨s, hs⟩ := ρ.surjective ⟨_, sI⟩
      refine ⟨s, s.2, ?_⟩
      rw [hρ s, hs, Gs _ sI]
      have : (⟨(q : ℝ) * ((t : ℝ) / q), mem _ sI⟩ : unitInterval) = t :=
        Subtype.ext (mul_div_cancel₀ _ q0.ne')
      rw [this, ht, χ.apply_symm_apply]
  · show (c.part 0 q).run 1 = F x0
    have e1 := hρ ⟨1, by simp⟩
    have e2 : ρ ⟨1, by simp⟩ = ⟨1, by simp⟩ := Subtype.ext (iso_one ρ)
    rw [e2] at e1
    change (c.part 0 q).run 1 = G 1 at e1
    rw [e1, Gs 1 (by simp)]
    have : (⟨(q : ℝ) * 1, mem 1 (by simp)⟩ : unitInterval) = q := Subtype.ext (mul_one _)
    rw [this, hq]

/-! ### The first meeting -/

/-- What the chain of meetings gives: a first common point of two simple curves apart from the start. -/
theorem first_meet {F G : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hG : ContinuousOn G unitInterval)
    (Gi : InjOn G unitInterval) (e1 : F 1 = G 1) {x1 : ℝ} (hx1 : 0 < x1) (hx1' : x1 ≤ 1)
    (hpos : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, F x = G y → ¬(x = 0 ∧ y = 0) → x1 ≤ x ∧ x1 ≤ y)
    (hchain : ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, ∀ x' ∈ unitInterval, ∀ y' ∈ unitInterval,
      F x = G y → F x' = G y' → x1 ≤ x → x1 ≤ x' → x < x' → y ≤ y') :
    ∃ x0 y0 : ℝ, 0 < x0 ∧ x0 ≤ 1 ∧ 0 < y0 ∧ y0 ≤ 1 ∧ F x0 = G y0 ∧
      ∀ x ∈ unitInterval, ∀ y ∈ unitInterval, F x = G y → ¬(x = 0 ∧ y = 0) → x0 ≤ x ∧ y0 ≤ y := by
  set Q : Set (ℝ × ℝ) := Icc x1 1 ×ˢ Icc x1 1 with hQ
  set M : Set (ℝ × ℝ) := Q ∩ (fun z => (F z.1, G z.2)) ⁻¹' diagonal Sph with hM
  have sub : Icc x1 1 ⊆ unitInterval := Icc_subset_Icc_left hx1.le
  have cont : ContinuousOn (fun z : ℝ × ℝ => (F z.1, G z.2)) Q :=
    ((hF.mono sub).comp continuousOn_fst fun z hz => hz.1).prodMk
      ((hG.mono sub).comp continuousOn_snd fun z hz => hz.2)
  have Mc : IsCompact M :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (cont.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) isClosed_diagonal)
      inter_subset_left
  have Mne : M.Nonempty := ⟨(1, 1), ⟨⟨hx1', le_rfl⟩, ⟨hx1', le_rfl⟩⟩, e1⟩
  obtain ⟨⟨x0, y0⟩, ⟨⟨hx, hy⟩, he⟩, hmin⟩ := Mc.exists_isMinOn Mne continuous_fst.continuousOn
  have he' : F x0 = G y0 := he
  refine ⟨x0, y0, hx1.trans_le hx.1, hx.2, hx1.trans_le hy.1, hy.2, he', fun x xI y yI e nz => ?_⟩
  obtain ⟨a, b⟩ := hpos x xI y yI e nz
  have m : (x, y) ∈ M := ⟨⟨⟨a, xI.2⟩, ⟨b, yI.2⟩⟩, e⟩
  have le : x0 ≤ x := hmin m
  refine ⟨le, ?_⟩
  rcases le.lt_or_eq with c | c
  · exact hchain x0 (sub hx) y0 (sub hy) x xI y yI he' e hx.1 a c
  · exact (Gi (sub hy) yI (by rw [← he', c, e])).le

end IGBlueprint.Lib.N46_1

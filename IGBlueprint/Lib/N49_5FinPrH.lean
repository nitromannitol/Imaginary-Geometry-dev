import IGBlueprint.Lib.N49_5FinPrG
import IGBlueprint.Lib.N22_1FinPost

/-!
# Node 49.5, `ProdStep`: the countable tests

`Tst`: the tests. `Gt`: the bands for which a test makes sense. `th`: the value of a test. `Fg`: what holds for almost every field. `Fg.lims`: for such a field the
test at the near targets converges to the test at the fixed one, and its conditional probability to `th`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N56_9Fin (fullLift properShape geometricBanks)

attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u : ℂ} {η : ℝ} {Z : BankPair} {C : Chamber}

instance cell_ne : Nonempty RoundCell := ⟨⟨id, fun _ _ => 0, ⟨fun _ => 0, ∅⟩⟩⟩

/-- The valid chart of a cell. -/
def Dc (K : ℝ) (w : Word) (u : ℂ) (Z : BankPair) (C : Chamber) : RoundCell := Classical.epsilon fun D => D.coverValid K w u Z C

/-- The disk of a label. -/
def cof (Z : BankPair) (i : ℕ) : Chamber := Classical.epsilon fun C => C ∈ Z.disks ∧ pt (planeList i) ∈ C.U

/-- The tests: labels, events for the pieces, events for the field, and a distance from the target. -/
abbrev Tst := Σ s : Finset ℕ, (s → List ℕ) × (s → List (Bx × ℕ)) × ℕ

/-- The distance from the target. -/
def et (t : Tst) : ℝ := 1 / ((t.2.2.2 : ℝ) + 2)

theorem et_pos (t : Tst) : 0 < et t := by unfold et; positivity
theorem et_lt (t : Tst) : et t < 1 := by
  unfold et; rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ t.2.2.2 := Nat.cast_nonneg _; linarith

/-- The disks of the labels are different, far from the target, and the windows lie in them. -/
structure Gt (u : ℂ) (t : Tst) (Z : BankPair) : Prop where
  inj : Function.Injective fun i : t.1 => cof Z i
  disk : ∀ i : t.1, cof Z i ∈ Z.disks
  lab : ∀ i : t.1, pt (planeList i) ∈ (cof Z i).U
  reg : ∀ i : t.1, closure (cof Z i).U ⊆ Reg (2 * et t)
  adm : ∀ i : t.1, Adm (On u (cof Z i).U) (t.2.2.1 i)

/-- An event of the field of the cell which is the given event of the original field. -/
def Es (K : ℝ) (w : Word) (u : ℂ) (Z : BankPair) (C : Chamber) (l : List (Bx × ℕ)) : Set HField :=
  Classical.epsilon fun E => MeasurableSet E ∧ (Dc K w u Z C).coverField K u ⁻¹' E = evA l

/-- The value of a test. -/
def th (K : ℝ) (w : Word) (u : ℂ) (t : Tst) (Z : BankPair) : ℝ :=
  (∏ i : t.1, Jd K (Dc K w u Z (cof Z i)) (Psi K (Dc K w u Z (cof Z i)) ⁻¹' evB (t.2.1 i) ∩ Es K w u Z (cof Z i) (t.2.2.1 i))).toReal

/-- The event of a test at the fixed target. -/
def Tx (K : ℝ) (w : Word) (u : ℂ) (t : Tst) : Set HField :=
  {g | ∀ i : t.1, pcs (planeList i) (geometricBanks K w u g, fullLift K w u g) ∈ evB (t.2.1 i) ∧ g ∈ evA (t.2.2.1 i)}

/-- The event of a test at a near target. -/
def Tn (K : ℝ) (w : Word) (u v : ℂ) (t : Tst) : Set HField :=
  {g | ∀ i : t.1, ypc v u (et t / 2) (gm u v (planeList i)) (geometricBanks K w v g, fullLift K w v g) ∈ evB (t.2.1 i) ∧ g ∈ evA (t.2.2.1 i)}

/-- What is used of the band and the path for one field. -/
structure Bg (u : ℂ) (Z : BankPair) (X : Curve) : Prop where
  ord : Z.ordered X
  start : X.start = pole
  finish : X.finish = pt 0
  half : ∀ C ∈ Z.disks, C.U ⊆ IGBlueprint.half
  cl : Z.closed ⊆ closure IGBlueprint.half
  inj : InjOn (coverDisk u) Z.occupied

theorem bg_of {g : HField} (h : properShape K w u g Z) : Bg u Z (fullLift K w u g) :=
  ⟨h.2.2.2.2.1.1, h.1.2.1, h.2.1, h.2.2.2.2.1.2.2.2, h.2.2.2.2.1.2.2.1, h.2.2.2.2.2.2.1⟩

theorem Bg.arc {X : Curve} (h : Bg u Z X) (s : Side) : N57_2Fin.Arc0 (Z s) := by
  obtain ⟨h1, h2, h3⟩ := h.ord.1 s
  refine ⟨h1, h2.trans h.finish, fun x hx => h.cl (Or.inr ?_), fun t ht e => ?_⟩
  · cases s; exacts [Or.inl hx, Or.inr hx]
  · exact ht.2.ne (h1 ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans (h3.trans h.start).symm))

theorem Bg.injC {X : Curve} (h : Bg u Z X) (hC : C ∈ Z.disks) : InjOn (coverDisk u) C.U := h.inj.mono fun _ hx => mem_iUnion₂.2 ⟨C, hC, hx⟩

theorem sh_of {X : Curve} (h : Bg u Z X) (hu : u ∈ H) (hC : C ∈ Z.disks) {D : RoundCell} (hD : D.coverValid K w u Z C) : Sh u D C.U := by
  have hs := hD.1.1
  have hh := h.half C hC
  refine ⟨hu, hh, h.injC hC, hs.1.1.1.2.2.1, fun z hz => ?_, hD.2.2.2.2.1⟩
  exact (hs.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun e => N17_2Comp.pole_not_mem_half (hh (e ▸ hs.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩))).differentiableWithinAt

theorem on_le {D : RoundCell} {U : Region} (h : Sh u D U) : On u U ≤ hWin := by
  show points (On u U) ⊆ H
  rw [h.points_on]; exact image_subset_iff.2 h.total.maps

theorem es_spec {D : RoundCell} (h : Sh u D C.U) {l : List (Bx × ℕ)} (hl : Adm (On u C.U) l) : ∃ E, MeasurableSet E ∧ D.coverField K u ⁻¹' E = evA l := by
  have h1 : MeasurableSet[MeasurableSpace.comap (D.coverField K u) inferInstance] (evA l) := by
    rw [h.sig, gen_ev (on_le h)]; exact MeasurableSpace.measurableSet_generateFrom ⟨l, hl, rfl⟩
  exact h1

/-- What holds for almost every field. -/
structure Fg (K : ℝ) (w : Word) (u : ℂ) (v : ℕ → ℂ) (κn : ℕ → BankPair → Measure HField) (g : HField) : Prop where
  shape : properShape K w u g (geometricBanks K w u g)
  link : ∀ C ∈ (geometricBanks K w u g).disks, ∀ᶠ n in atTop,
    Link u (v n) (geometricBanks K w u g) (fullLift K w u g) (geometricBanks K w (v n) g) (fullLift K w (v n) g) C
  prod : ∀ n, ∃ d, N57_2Fin.coverGraphs K w (v n) (geometricBanks K w (v n) g) d (κn n (geometricBanks K w (v n) g))
  shapen : ∀ n, properShape K w (v n) g (geometricBanks K w (v n) g)
  same : ∀ n, ∀ᵐ x ∂κn n (geometricBanks K w (v n) g), geometricBanks K w (v n) x = geometricBanks K w (v n) g
  shapex : ∀ n, ∀ᵐ x ∂κn n (geometricBanks K w (v n) g), properShape K w (v n) x (geometricBanks K w (v n) x)
  null : ∀ n t, Near (v n) u (et t / 2) → (∀ i, Adm hWin (t.2.2.1 i)) → NullMeasurableSet (Tn K w u (v n) t) (κn n (geometricBanks K w (v n) g))

variable {v : ℕ → ℂ} {κn : ℕ → BankPair → Measure HField} {g : HField}

namespace Fg

variable (h : Fg K w u v κn g) (hu : u ∈ H) (hvH : ∀ n, v n ∈ H) (hv : Tendsto v atTop (𝓝 u))
include h hu hvH hv

theorem po (hη : 0 < η) (h1 : η < 1) (hC : C ∈ (geometricBanks K w u g).disks) (hr : closure C.U ⊆ Reg (2 * η)) :
    ∀ᶠ n in atTop, Po u (v n) η (geometricBanks K w u g) (geometricBanks K w (v n) g) C ∧
      (C.piece (fullLift K w u g)).map (mv u (v n)) = (C.image (mv u (v n))).piece (fullLift K w (v n) g) := by
  have b := bg_of h.shape
  filter_upwards [h.link C hC, cmp_ev hu hvH hv hη h1, near_ev hu hv (half_pos hη) (by linarith)] with n a1 a2 a3
  exact ⟨⟨a2, a3.2, hC, b.arc, fun s => (b.ord.1 s).2.2.trans b.start, b.half C hC, hr, a1.disk, a1.arcs, a1.secs, (bg_of (h.shapen n)).injC a1.disk⟩, a1.chord⟩

/-- **The charts exist.** -/
theorem valid (hK : 0 < K) (hC : C ∈ (geometricBanks K w u g).disks) : (Dc K w u (geometricBanks K w u g) C).coverValid K w u (geometricBanks K w u g) C := by
  refine Classical.epsilon_spec (p := fun D : RoundCell => D.coverValid K w u (geometricBanks K w u g) C) ?_
  obtain ⟨n, hn⟩ := (h.link C hC).exists
  obtain ⟨η, h1, h2⟩ := hn.far
  have hη : 0 < η / 2 := half_pos h1.1
  obtain ⟨n, p, -⟩ := (h.po hu hvH hv hη (by linarith [h1.2.1, h1.1]) hC (by rw [mul_div_cancel₀ _ two_ne_zero]; exact h2)).exists
  obtain ⟨d, hd⟩ := h.prod n
  obtain ⟨ρ, -, h3⟩ := exists_tr hK p (hd.1.1 _ p.disk').1
  exact ⟨_, h3⟩

/-- **The tests at the near targets.** -/
theorem level' (hK : 4 < K) (t : Tst) (hG : Gt u t (geometricBanks K w u g)) (E : t.1 → Set HField)
    (hE : ∀ i, MeasurableSet (E i) ∧ (Dc K w u (geometricBanks K w u g) (cof (geometricBanks K w u g) i)).coverField K u ⁻¹' E i = evA (t.2.2.1 i)) :
    ∀ᶠ n in atTop, (g ∈ Tn K w u (v n) t ↔ g ∈ Tx K w u t) ∧ κn n (geometricBanks K w (v n) g) (Tn K w u (v n) t) =
      ∏ i : t.1, Jd K (Dc K w u (geometricBanks K w u g) (cof (geometricBanks K w u g) i))
        (Psi K (Dc K w u (geometricBanks K w u g) (cof (geometricBanks K w u g) i)) ⁻¹' evB (t.2.1 i) ∩ E i) := by
  have hall := eventually_all.2 fun i : t.1 => h.po hu hvH hv (et_pos t) (et_lt t) (hG.disk i) (hG.reg i)
  filter_upwards [hall] with n hn
  refine ⟨?_, ?_⟩
  · refine forall_congr' fun i => ?_
    rw [level_path (hn i).1 (bg_of h.shape).ord (bg_of (h.shapen n)).ord (hn i).2 (hG.lab i)]
  · obtain ⟨d, hd⟩ := h.prod n
    have k := level hK (c := fun i : t.1 => cof (geometricBanks K w u g) i) hG.inj (fun i => (hn i).1) hd
      (D := Dc K w u (geometricBanks K w u g)) (fun i => h.valid hu hvH hv (by linarith) (hG.disk i)) (Zx := geometricBanks K w (v n))
      (z := fun i : t.1 => planeList i) hG.lab (h.same n)
      (by filter_upwards [h.same n, h.shapex n] with x a1 a2; rw [← a1]; exact (bg_of a2).ord) t.2.1 (E := E) fun i => (hE i).1
    rw [← k]
    congr 1
    ext x
    refine forall_congr' fun i => ?_
    rw [← (hE i).2]; rfl

theorem spec (hK : 0 < K) (t : Tst) (hG : Gt u t (geometricBanks K w u g)) (i : t.1) :
    MeasurableSet (Es K w u (geometricBanks K w u g) (cof (geometricBanks K w u g) i) (t.2.2.1 i)) ∧
      (Dc K w u (geometricBanks K w u g) (cof (geometricBanks K w u g) i)).coverField K u ⁻¹'
        Es K w u (geometricBanks K w u g) (cof (geometricBanks K w u g) i) (t.2.2.1 i) = evA (t.2.2.1 i) :=
  Classical.epsilon_spec (p := fun E => MeasurableSet E ∧ (Dc K w u (geometricBanks K w u g) (cof (geometricBanks K w u g) i)).coverField K u ⁻¹' E = evA (t.2.2.1 i))
    (es_spec (sh_of (bg_of h.shape) hu (hG.disk i) (h.valid hu hvH hv hK (hG.disk i))) (hG.adm i))

/-- The value of a test, from any choice of the events. -/
theorem th_eq (hK : 4 < K) (t : Tst) (hG : Gt u t (geometricBanks K w u g)) (E : t.1 → Set HField)
    (hE : ∀ i, MeasurableSet (E i) ∧ (Dc K w u (geometricBanks K w u g) (cof (geometricBanks K w u g) i)).coverField K u ⁻¹' E i = evA (t.2.2.1 i)) :
    th K w u t (geometricBanks K w u g) = (∏ i : t.1, Jd K (Dc K w u (geometricBanks K w u g) (cof (geometricBanks K w u g) i))
        (Psi K (Dc K w u (geometricBanks K w u g) (cof (geometricBanks K w u g) i)) ⁻¹' evB (t.2.1 i) ∩ E i)).toReal := by
  obtain ⟨n, h1, h2⟩ := ((h.level' hu hvH hv hK t hG E hE).and (h.level' hu hvH hv hK t hG _ (h.spec hu hvH hv (by linarith) t hG))).exists
  unfold th
  rw [← h1.2, ← h2.2]

/-- **The limits.** -/
theorem lims (hK : 4 < K) (t : Tst) (ha : ∀ i, Adm hWin (t.2.2.1 i)) (hG : Gt u t (geometricBanks K w u g)) :
    Tendsto (fun n => (Tn K w u (v n) t).indicator (fun _ => (1 : ℝ)) g) atTop (𝓝 ((Tx K w u t).indicator (fun _ => 1) g)) ∧
      Tendsto (fun n => ∫ x, (Tn K w u (v n) t).indicator (fun _ => (1 : ℝ)) x ∂κn n (geometricBanks K w (v n) g)) atTop
        (𝓝 (th K w u t (geometricBanks K w u g))) := by
  have h1 := h.level' hu hvH hv hK t hG _ (h.spec hu hvH hv (by linarith) t hG)
  constructor
  · refine tendsto_const_nhds.congr' (h1.mono fun n hn => ?_)
    show _ = (Tn K w u (v n) t).indicator (fun _ => (1 : ℝ)) g
    by_cases hx : g ∈ Tx K w u t
    · rw [indicator_of_mem hx, indicator_of_mem (hn.1.2 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem fun hh => hx (hn.1.1 hh)]
  · refine tendsto_const_nhds.congr' ((h1.and (near_ev hu hv (half_pos (et_pos t)) (by linarith [et_lt t, et_pos t]))).mono fun n hn' => ?_)
    obtain ⟨hn, hN⟩ := hn'
    show _ = ∫ x, (Tn K w u (v n) t).indicator (fun _ => (1 : ℝ)) x ∂κn n (geometricBanks K w (v n) g)
    rw [integral_indicator₀ (h.null n t hN.2 ha), setIntegral_const, smul_eq_mul, mul_one]
    show (_ : ENNReal).toReal = (κn n _ _).toReal
    rw [hn.2]

end Fg

end IGBlueprint.Lib.N49_5Fin

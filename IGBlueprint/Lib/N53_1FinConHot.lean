import IGBlueprint.Lib.N53_1FinConFul
import IGBlueprint.Lib.N53_1FinConLaw
import IGBlueprint.Lib.N53_1FinSDefs
import IGBlueprint.Lib.N53_1FinPrs
import IGBlueprint.Lib.N48_6FinCov

/-!
# Node 53.1: the facts in the cells, given the walls

`Hot`: what one cell needs at the point `x` of its half-plane over the label. The point depends on the walls, so it is put into the list of the half-plane: `lst x`.
`hot_all`: given the walls almost every field has this in all cells at once. Two lenses with one key have one field, so there are countably many cases.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.Lib.N28_2Fin (ratC)
open IGBlueprint.Lib.N43_1Fin (Basis codeO ratW ratW_basis RatIx)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N36_2Fin (ang Wp dl project_dl liftMap_dl)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier Rigid Reads)
open IGBlueprint.Lib.N40_4Fin (walls)
open IGBlueprint.Lib.N42_4Fin (Gd Vl Rl rl_exists rl_unique arg2_eq exists_key2)
open IGBlueprint.Lib.N29_8Plane (Key toCode ext0)

/-- `HostStepS` for a carrier with the properties `Rigid` and `Reads`. -/
def HostStepT : Prop := ∀ (K : ℝ) (G : HGraph), Inp K G → ∀ S : Set Sample, Carrier (dual K) S → Rigid (dual K) S → (∀ y ∈ S, Reads (dual K) y.1 y.2.2) →
  ∀ {ι : Type} [Countable ι] (q : ℕ → ℂ) (w : ι → Window × Window), denseList hWin q → Basis (points hWin) w → ∀ n, ∀ᵐ h ∂UU K, HostGoodS K G S q w (q n) h

/-! ### A change of the lens -/

theorem map_eqOn {C : Curve} {Φ Ψ : SphereMap} (h : EqOn Φ Ψ C.trace) : C.map Φ = C.map Ψ := by
  rw [N17_3Fin.map_fun, N17_3Fin.map_fun]
  exact N17_2Chart.ofFun_congr fun u => h ⟨u, u.2, rfl⟩

theorem Part.congr {k : ℝ} {D : Window} {F F' : ℂ → ℂ} {A A' : ℂ → ℝ} {g : HField} {h : PlaneField} (P : Part k D F A g h) (h1 : EqOn F F' (points D)) (h2 : EqOn A A' (points D)) :
    Part k D F' A' g h := fun O hO hD => by
  have h3 : points O ⊆ points D := subset_closure.trans hD
  rw [P O hO hD]
  exact N14_1.pullAdd_congrOn (h1.mono h3) (fun z hz => by show -chi k * A z = -chi k * A' z; rw [h2 (h3 hz)]) _

theorem Cod.congr {ι : Type} {k : ℝ} {l l' : Lens} {q : ℕ → ℂ} {w : ι → Window × Window} {x v : ℂ} {g : HField} (C : Cod k l q w x v g)
    (h1 : ∀ z ∈ H, l.liftMap z = l'.liftMap z) (h2 : ∀ z ∈ H, l.argument z = l'.argument z) : Cod k l' q w x v g := by
  have e1 : EqOn l'.project l.project H := fun z hz => congrArg Complex.exp (h1 z hz).symm
  have e2 : ∀ c, EqOn (chg l' c) (chg l c) H := fun c z hz => by unfold chg; rw [h1 z hz, h2 z hz]
  have e3 : ∀ {C : Curve}, C.trace ⊆ pt '' H → C.map (atInfinity l'.project) = C.map (atInfinity l.project) := fun hC => map_eqOn fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hC hy; exact congrArg pt (e1 hz)
  have e4 : ∀ (c : ℚ × ℚ) (ρ : ℚ), points (ballWin (ratC c) (ρ:ℝ)) = ball (ratC c) ρ := fun c ρ => isOpen_ball.interior_eq
  have e5 : ∀ {c : ℚ × ℚ} {ρ : ℚ} {m : ℤ} {h : PlaneField}, ball (ratC c) ρ ⊆ H → Part k (ballWin (ratC c) ρ) l'.project (chg l' (2 * π * m)) g h →
      Part k (ballWin (ratC c) ρ) l.project (chg l (2 * π * m)) g h := fun hb P => P.congr (e1.mono (by rw [e4]; exact hb)) ((e2 _).mono (by rw [e4]; exact hb))
  refine ⟨C.tr, fun e c ρ m hb h P u hu i₂ hi hW => ?_, fun e c ρ m hb hx h P i₂ hi hW p hp hpb => ?_⟩
  · have h3 := C.str e c ρ m hb h (e5 hb P) u hu i₂ hi (by rwa [← (e1.mono hb).image_eq])
    have h4 : (fun p : Ix q w => (cds k (ang e) q w g p).map (atInfinity l'.project)) = fun p => (cds k (ang e) q w g p).map (atInfinity l.project) := funext fun p => e3 (C.tr e p)
    rw [h4]; exact h3
  · obtain ⟨C₀, a1, a2, a3⟩ := C.ini e c ρ m hb hx h (e5 hb P) i₂ hi (by rwa [← (e1.mono hb).image_eq]) p hp hpb
    exact ⟨C₀, a1, a2, (e3 (a2.trans (image_mono hb))).trans a3⟩

/-! ### The list of the half-plane -/

theorem exists_dl : ∃ q : ℕ → ℂ, denseList hWin q := by
  have : Nonempty H := ⟨⟨Complex.I, N29_8Plane.I_mem⟩⟩
  refine ⟨fun n => (TopologicalSpace.denseSeq H n : ℂ), ?_, fun z hz => ?_⟩
  · rintro _ ⟨n, rfl⟩; exact (TopologicalSpace.denseSeq H n).2
  · have h1 := (TopologicalSpace.denseRange_denseSeq H).closure_range ▸ mem_univ (⟨z, hz⟩ : H)
    have h2 := image_closure_subset_closure_image continuous_subtype_val (mem_image_of_mem Subtype.val h1)
    rwa [← range_comp] at h2

/-- A dense list of the half-plane which starts with `x`. -/
def lst (x : ℂ) : ℕ → ℂ := fun n => n.casesOn x (Classical.choose exists_dl)

theorem lst_dense {x : ℂ} (hx : x ∈ H) : denseList hWin (lst x) := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec exists_dl
  refine ⟨?_, h2.trans (closure_mono ?_)⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hx
    | succ n => exact h1 ⟨n, rfl⟩
  · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩

/-- The windows of the half-plane. -/
abbrev hW : RatIx (points hWin) → Window × Window := ratW (points hWin)

theorem lst_ix {x : ℂ} (hx : x ∈ H) : ∃ i : Ix (lst x) hW, lst x i.1.1 = x := by
  obtain ⟨i, h1, -⟩ := (ratW_basis (points hWin)).ex {x} H isCompact_singleton isConnected_singleton N29_7Fin.H_open (singleton_subset_iff.2 hx) Subset.rfl
  exact ⟨⟨(0, i), h1 rfl⟩, rfl⟩

/-! ### The cells -/

/-- What one cell needs at the point `x`. -/
structure Hot (K : ℝ) (G : HGraph) (S : Set Sample) (p : Seed) (l : Lens) (x w : ℂ) (y : PlaneField) : Prop where
  good : HostGoodS K G S (lst x) hW x (ufd p l y)
  pers : ∀ e, Pers K (lst x) hW (ufd p l y) e
  cod : ∀ m : ℤ, Cod p.q (dl l m) (lst x) hW x w (ufd p l y)

variable {K : ℝ} {G : HGraph} {S : Set Sample} {p : Seed} {d : Walls} {l l' : Lens} {x w : ℂ} {y : PlaneField}

theorem arg_dl (l : Lens) (m : ℤ) (z : ℂ) : (dl l m).argument z = l.argument z := rfl

theorem Hot.congr (h : Hot K G S p l x w y) (hL : N29_7Fin.LiftOK l) (hL' : N29_7Fin.LiftOK l') (h1 : ∀ z ∈ H, l.liftMap z = l'.liftMap z)
    (h2 : ∀ z ∈ H, l.argument z = l'.argument z) (h3 : l.field p 0 y = l'.field p 0 y) : Hot K G S p l' x w y := by
  have e : ufd p l' y = ufd p l y := by unfold ufd; rw [h3]
  refine ⟨e ▸ h.good, e ▸ h.pers, fun m => ?_⟩
  rw [e]
  refine (h.cod m).congr (fun z hz => ?_) fun z hz => ?_
  · rw [liftMap_dl hL (N29_7Fin.H_sub hz), liftMap_dl hL' (N29_7Fin.H_sub hz), h1 z hz]
  · rw [arg_dl, arg_dl, h2 z hz]

/-- **One cell.** -/
theorem hot_one (hH : HostStepT) (I : Inp K G) (hp : p.sector K) (hS : Carrier (dual K) S) (hRg : Rigid (dual K) S) (hRd : ∀ y ∈ S, Reads (dual K) y.1 y.2.2)
    (hd : Gd p d) (hl : l.occupied p d) {μ : Measure PlaneField} (hμ : HasLawOn μ (l.field p 0) (gapHeights p.q).law) (hx : x ∈ H) (hxw : l.project x = w) :
    ∀ᵐ y ∂μ, Hot K G S p l x w y := by
  have hK := I.narrow
  have hk : flowing (dual K) := ⟨N15_1.dual_pos hK.1, N15_1.dual_lt_four hK.1⟩
  have hq : p.q = dual K := hp.2.1
  have hb := ratW_basis (points hWin)
  have hld := lst_dense hx
  have hm : Harmonic (points hWin) (plainHeights (dual (dual K))).mean := N36_2Fin.plain_hrm _
  have h1 := ufd_ae hK hq hμ (hH K G I S hS hRg hRd (lst x) hW hld hb 0)
  have h2 := ufd_ae hK hq hμ (pers_ae hK (q := lst x) hb hm)
  have hinj : InjOn l.project H := (N40_4Fin.project_conf hl.1 hd.inj).2.1
  have h3 : ∀ᵐ y ∂μ, ∀ m : ℤ, Cod (dual K) (dl l m) (lst x) hW x w (ufd p l y) := ae_all_iff.2 fun m => ufd_ae hK hq hμ
    (cod_ae (l := dl l m) hk hm (N36_2Fin.valid_dl hl.1.1 (hd.lift hl) m) (by rw [project_dl]; exact hinj) hld hb (by rw [project_dl]; exact hxw))
  filter_upwards [h1, h2, h3] with y a1 a2 a3
  exact ⟨a1, a2, fun m => by rw [hq]; exact a3 m⟩

/-- **All cells.** -/
theorem hot_all (hH : HostStepT) (I : Inp K G) (hp : p.sector K) (hS : Carrier (dual K) S) (hRg : Rigid (dual K) S) (hRd : ∀ y ∈ S, Reads (dual K) y.1 y.2.2)
    {ℓ : Walls → N42_4Fin.Lq} (hd : Gd p d) (hv : Vl p ℓ d) {μ : Measure PlaneField} (hμ : ∀ l : Lens, l.occupied p d → HasLawOn μ (l.field p 0) (gapHeights p.q).law) (w : ℂ) :
    ∀ᵐ y ∂μ, ∀ l : Lens, l.occupied p d → l.scaled → ∀ x ∈ H, l.project x = w → Hot K G S p l x w y := by
  have h1 : ∀ᵐ y ∂μ, ∀ (n j : ℕ) (k : ℤ), ∀ l : Lens, l.occupied p d → l.scaled → Key l n j k → ∀ x ∈ H, l.project x = w → Hot K G S p l x w y := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun j => ae_all_iff.2 fun k => ?_
    by_cases hex : ∃ l : Lens, l.occupied p d ∧ l.scaled ∧ Key l n j k ∧ ∃ x ∈ H, l.project x = w
    swap
    · exact ae_of_all _ fun y l hl hs hk x hx e => absurd ⟨l, hl, hs, hk, x, hx, e⟩ hex
    obtain ⟨l, hl, hs, hk, x, hx, e⟩ := hex
    filter_upwards [hot_one hH I hp hS hRg hRd hd hl (hμ l hl) hx e] with y hy l' hl' hs' hk' x' hx' e'
    obtain ⟨c, c', hR⟩ := rl_exists hd hv hl hs hk
    obtain ⟨a1, a2⟩ := rl_unique hd hv hl hs hk hR
    obtain ⟨b1, b2⟩ := rl_unique hd hv hl' hs' hk' hR
    have a3 := arg2_eq hl.1.1 hk hR.arg hR.chart.diff hR.chart.injOn a1
    have b3 := arg2_eq hl'.1.1 hk' hR.arg hR.chart.diff hR.chart.injOn b1
    have h1 : ∀ z ∈ H, l.liftMap z = l'.liftMap z := fun z hz => (a1 z hz).symm.trans (b1 z hz)
    have hxx : x' = x := (N40_4Fin.project_conf hl.1 hd.inj).2.1 hx' hx (by
      rw [e, ← e']; exact congrArg Complex.exp (h1 x' hx'))
    subst hxx
    exact hy.congr (hd.lift hl) (hd.lift hl') h1 (fun z hz => (a3 z hz).symm.trans (b3 z hz)) ((a2 y).symm.trans (b2 y))
  filter_upwards [h1] with y hy l hl hs x hx e
  obtain ⟨n, j, k, hk⟩ := exists_key2 (hd.lift hl) hs
  exact hy n j k l hl hs hk x hx e

end IGBlueprint.Lib.N53_1Fin

import IGBlueprint.Lib.N53_1FinKClk
import IGBlueprint.Lib.N53_1FinKCtc
import IGBlueprint.Lib.N53_1FinFloFol

/-!
# Node 53.1, `HostStep`: the path of a label

`Lnc`: a curve `c` from the label `x` in a small set, a prefix of a curve of the list. `Bet`: the path `β` which follows `c` for a while and goes on along the ray of a
mark. `exists_bet`: such a path exists if `c` and the ray share an early stretch. Then: the first clauses of `Flow`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N28_4Fin (Ridge Mat crv)

local notation "I" => unitInterval

variable {ι : Type}

/-- The curve from a label. -/
structure Lnc (K : ℝ) (q : ℕ → ℂ) (w : ι → Window × Window) (h : HField) (x : ℂ) (s : Side) (V : Set ℂ) (c : Curve) : Prop where
  start : c.run 0 = pt x
  sub : c.trace ⊆ pt '' V
  loc : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d > t, InjOn c.run (Icc t d)
  ini : ∀ p : Ix q w, q p.1.1 = x → ∃ c₀ : Curve, c₀.Prefix c ∧ c₀.Prefix (cds (dual K) (ang s) q w h p) ∧ ∃ r ∈ I, c₀.run r ≠ c₀.run 0
  code : ∃ p : Ix q w, c.Prefix (cds (dual K) (ang s) q w h p)

/-- The path `β` follows `c` up to the time `r₁` and the path `ζ` from the time `r₀` on, with the clock `κ`. -/
structure Bet (ζ : ℝ → ℂ) (T : ℝ) (V : Set ℂ) (c : Curve) (β : ℝ → ℂ) (κ : ℝ → ℝ) (r₀ r₁ ρ₁ : ℝ) : Prop where
  r0 : 0 < r₀
  r01 : r₀ < r₁
  r1 : r₁ < 1
  one : ∀ t ∈ Icc 0 r₁, pt (β t) = c.run t
  inV : ∀ t ∈ Icc 0 r₁, β t ∈ V
  two : ∀ t ≥ r₀, β t = ζ (κ t)
  kc : ContinuousOn κ (Ici r₀)
  km : StrictMonoOn κ (Ici r₀)
  lin : ∀ t ≥ r₁, κ t = t + (ρ₁ - r₁)
  lt : ρ₁ < T
  pre : ∀ r ≤ ρ₁, ζ r ∈ V

variable {k : ℝ} {E E' : ℂ → PlaneRay} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens} {qq : ℕ → ℂ} {i m : ℕ}

namespace Pln
variable (G : Pln k E E' (range qq) δ A P s₀ s₁ t₀ t₁ l (qq i) (qq m))
include G

/-- A point over a point of the ray is the point of the ray in the half-plane. -/
theorem lm_over {s : Side} {b : ℝ → ℂ} (hb : G.Lft s b) {v : ℂ} (hv : v ∈ H) {r : ℝ} (e : l.chartAt (qq i) (pt v) = pt (G.ray s r)) : l.liftMap v = b r := by
  rw [G.at_cl (subset_closure hv), ← hb.val r] at e
  exact (G.one_copy (G.dom_gap (G.lm_bij.mapsTo hv)) (hb.up r) (hb.dn r) (add_right_cancel (OnePoint.coe_injective e)).symm).symm

theorem before {s : Side} {b : ℝ → ℂ} (hb : G.Lft s b) {T tT : ℝ} (hT : Mat (G.ray s) (G.wall s) T tT) {r : ℝ} (hr : b r ∈ points l.dom) : r < T := by
  by_contra hc
  obtain ⟨F, hF⟩ := hb.fol _ _ hT
  exact G.dom_off s hr ⟨_, (hF ⟨r, not_lt.1 hc⟩).symm⟩

/-- **The path exists.** -/
theorem exists_bet {s : Side} {b : ℝ → ℂ} (hb : G.Lft s b) {M : Set ℂ} {T T₁ tT : ℝ} {ζ : ℝ → ℂ} (Z : G.Zet s b M T T₁ ζ) (hT : Mat (G.ray s) (G.wall s) T tT)
    (hcF : ContinuousOn (l.chartAt (qq i)) (closure half)) {V : Set ℂ} (hV : V ⊆ H) {c : Curve} (hc : c.trace ⊆ pt '' V)
    (h : (c.map (l.chartAt (qq i))).sharesEarly (crv (G.ray s) (qq m)) (l.chartAt (qq i) '' (pt '' V))) :
    ∃ β κ r₀ r₁ ρ₁, Bet ζ T V c β κ r₀ r₁ ρ₁ := by
  have hch : c.trace ⊆ half := hc.trans (image_mono hV)
  obtain ⟨a, a', haa, σ, σc, σm, hσ, hpre⟩ := early_clk (G.ridge s) (hcF.mono (hch.trans subset_closure)) (G.chart_inj.mono hch) h
  -- a smaller interval of time
  set ρ₀ := (2 * a + a') / 3 with hρ₀
  set ρ₁ := (a + 2 * a') / 3 with hρ₁
  have h0 : a < ρ₀ := by rw [hρ₀]; linarith
  have h1 : ρ₀ < ρ₁ := by rw [hρ₀, hρ₁]; linarith
  have h2 : ρ₁ < a' := by rw [hρ₁]; linarith
  have hs : Icc ρ₀ ρ₁ ⊆ Icc a a' := Icc_subset_Icc h0.le h2.le
  have m0 : ρ₀ ∈ Icc ρ₀ ρ₁ := ⟨le_rfl, h1.le⟩
  have m1 : ρ₁ ∈ Icc ρ₀ ρ₁ := ⟨h1.le, le_rfl⟩
  obtain ⟨R, Rc, Rm, Rv, Ri⟩ := inv_clk h1.le (σc.mono hs) (σm.mono hs)
  set r₀ := σ ρ₀ with hr₀
  set r₁ := σ ρ₁ with hr₁
  have p0 : 0 < r₀ := (hσ a ⟨le_rfl, haa.le⟩).1.1.trans_lt (σm ⟨le_rfl, haa.le⟩ (hs m0) h0)
  have p1 : r₁ < 1 := (σm (hs m1) ⟨haa.le, le_rfl⟩ h2).trans_le (hσ a' ⟨haa.le, le_rfl⟩).1.2
  have p01 : r₀ < r₁ := σm (hs m0) (hs m1) h1
  have hI : ∀ {t}, t ∈ Icc 0 r₁ → t ∈ I := fun ht => ⟨ht.1, ht.2.trans p1.le⟩
  have hγ : ∀ t ∈ I, ∃ v ∈ V, pt v = c.run t := fun t ht => hc ⟨t, ht, rfl⟩
  have hγ' : ∀ t : ℝ, ∃ v, t ∈ I → v ∈ V ∧ pt v = c.run t := fun t => by
    by_cases ht : t ∈ I
    · obtain ⟨v, h, h'⟩ := hγ t ht; exact ⟨v, fun _ => ⟨h, h'⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose γ hγ using hγ'
  have hbr : ∀ ρ ∈ Icc ρ₀ ρ₁, l.liftMap (γ (σ ρ)) = b ρ := fun ρ hρ => by
    obtain ⟨a1, a2⟩ := hσ ρ (hs hρ)
    exact G.lm_over hb (hV (hγ _ a1).1) (by rw [(hγ _ a1).2]; exact a2)
  have hlt : ρ₁ < T := G.before hb hT (hbr ρ₁ m1 ▸ G.lm_bij.mapsTo (hV (hγ _ (hσ _ (hs m1)).1).1))
  have hζγ : ∀ ρ ∈ Icc ρ₀ ρ₁, ζ ρ = γ (σ ρ) := fun ρ hρ =>
    G.lm_inj (Z.cl _ (hρ.2.trans (hlt.le.trans Z.lt.le))) (subset_closure (hV (hγ _ (hσ _ (hs hρ)).1).1)) ((Z.val _ (hρ.2.trans (hlt.le.trans Z.lt.le))).trans (hbr ρ hρ).symm)
  have R1 : R r₁ = ρ₁ := Ri _ m1
  set β : ℝ → ℂ := fun t => if t ≤ r₁ then γ t else ζ (t + (ρ₁ - r₁)) with hβ
  set κ : ℝ → ℝ := fun t => if t ≤ r₁ then R t else t + (ρ₁ - r₁) with hκ
  have k1 : ∀ t ≤ r₁, κ t = R t := fun t ht => ite_eq_left ht
  have k2 : ∀ t ≥ r₁, κ t = t + (ρ₁ - r₁) := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h, k1 _ le_rfl, R1]; ring
    · exact ite_eq_right (not_le.2 h)
  have b1 : ∀ t ≤ r₁, β t = γ t := fun t ht => ite_eq_left ht
  have hun : Ici r₀ = Icc r₀ r₁ ∪ Ici r₁ := (Icc_union_Ici_eq_Ici p01.le).symm
  refine ⟨β, κ, r₀, r₁, ρ₁, p0, p01, p1, fun t ht => by rw [b1 t ht.2]; exact (hγ t (hI ht)).2, fun t ht => by rw [b1 t ht.2]; exact (hγ t (hI ht)).1, fun t ht => ?_, ?_, ?_, k2, hlt, fun r hr => ?_⟩
  · rcases le_or_gt t r₁ with h | h
    · obtain ⟨a1, a2⟩ := Rv t ⟨ht, h⟩
      rw [b1 t h, k1 t h, hζγ _ a1, a2]
    · rw [k2 t h.le]; exact ite_eq_right (not_le.2 h)
  · rw [hun]
    exact (Rc.congr fun t ht => k1 t ht.2).union_of_isClosed (ContinuousOn.congr (by fun_prop) fun t ht => k2 t ht) isClosed_Icc isClosed_Ici
  · rw [hun]
    refine StrictMonoOn.union (c := r₁) (Rm.congr fun t ht => (k1 t ht.2).symm) (fun x hx y hy hxy => ?_) ⟨⟨p01.le, le_rfl⟩, fun x hx => hx.2⟩ ⟨self_mem_Ici, fun x hx => hx⟩
    rw [k2 x hx, k2 y hy]; linarith
  · obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := hpre r (hr.trans h2.le)
    have h3 := G.lm_over hb (hV hv) e
    have h4 : r ≤ T₁ := hr.trans (hlt.le.trans Z.lt.le)
    rwa [G.lm_inj (Z.cl r h4) (subset_closure (hV hv)) ((Z.val r h4).trans h3.symm)]

end Pln
end IGBlueprint.Lib.N53_1Fin

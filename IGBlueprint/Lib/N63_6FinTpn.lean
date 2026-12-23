import IGBlueprint.Lib.N63_6FinTpm
import IGBlueprint.Lib.N62_7FinWrd

/-!
# Node 63.6: the heights of two matching landings, and the step of the charts

`Mch.outer_val`, `Mch.inner_val`: the heights beyond the corners and on the banks. `matchStep : MatchStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Hc hf ext)
open IGBlueprint.Lib.N62_7Fin (Slit viewed)

theorem not_mem_view {a : Arrival} {s : Side} {y : ℝ} (hy : y ∉ (a.viewedData s).changes) : a.port s + s.sign * y ∉ a.slitData.changes := fun h => hy (by
  refine Finset.mem_image.2 ⟨_, h, ?_⟩
  rw [show s.sign * (a.port s + s.sign * y - a.port s) = s.sign * s.sign * y by ring, sgn_sq, one_mul])

theorem inner_opp (k : ℝ) (n : ℤ) (s : Side) : s.sign * arriveHeight k n s.opp = lam k - (s.select n (1 - n) : ℤ) * period k := by
  cases s
  · simp [arriveHeight, Side.sign, Side.select, Side.opp]; ring
  · simp [arriveHeight, Side.sign, Side.select, Side.opp]; ring

theorem sel_tw (ω s : Side) (n : ℤ) : (tw ω s).select (1 - n) n = ω.select (1 - s.select (1 - n) n) (s.select (1 - n) n) := by
  cases ω <;> cases s <;> simp [tw, Side.select, Side.opp]

theorem sel_tw' (ω s : Side) (n : ℤ) : (tw ω s).select n (1 - n) = ω.select (s.select (1 - n) n) (1 - s.select (1 - n) n) := by
  cases ω <;> cases s <;> simp [tw, Side.select, Side.opp]

namespace Mch

variable {E E' : SharedEnd} {O : Region} {a b : Arrival} {G G' : ℂ → ℂ} {ω : Side} {φ θ h θ' t : ℂ → ℂ} {ρ : ℝ}
  (M : Mch E E' O a b G G' ω φ θ h θ' t ρ)
include M

/-- **The height beyond the corners is the germ in the window.** -/
theorem outer_val {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) (ho : (φ u).re ∉ Icc (-a.width) 0) (hn : (φ u).re ∉ (a.viewedData (tw ω E.ori)).changes) :
    (a.viewedData (tw ω E.ori)).value (φ u).re = ω.sign * E.germ a (ω.sign * (t u).re) ∧
      (value (E.place (realPt (ω.sign * (t u).re)))).re ∉ a.b.changes ∧ ω.sign * (t u).re ∈ Ioo (-2:ℝ) 2 := by
  set s := tw ω E.ori with hs
  have hU := rup hu
  have hout : a.port s + s.sign * (φ u).re ∉ Icc (a.port .left) (a.port .right) := beyond M.slit s ho
  have hr : (t u).im = 0 := by
    refine (gc_gw M.win ω).im_zero (M.chs.mem _ hU).1 ?_
    rw [(M.chs.val _ hU).2, M.sym.real hu]
    unfold fs
    rw [sg_im, sg_real, ← ofReal_add, (M.slit.out_real hout).2, ofReal_im]
  have hτ : tu ω t u = realPt (ω.sign * (t u).re) := by
    unfold tu; rw [real_of hr, sg_real, ofReal_re]; rfl
  have hv := M.rglue hu
  rw [hτ, ← hs] at hv
  have hc : a.port s + s.sign * (φ u).re < a.corners.1 ∨ a.corners.2 < a.port s + s.sign * (φ u).re := by
    rcases not_and_or.1 hout with h1 | h1
    · exact Or.inl (not_le.1 h1)
    · exact Or.inr (not_le.1 h1)
  refine ⟨?_, fun h1 => ?_, ?_⟩
  · show s.sign * (if _ ∨ _ then _ else _) = ω.sign * (E.ori.sign * a.angleData.value _)
    rw [ite_eq_left hc, hv, ← mul_assoc, hs, tw_sign]
  · refine not_mem_view hn ?_
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, h1, ?_⟩)))
    exact N62_7Fin.old_eq M.slit hout (by rw [hv])
  · have h1 : |(t u).re| < 2 := (abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 (M.chs.mem _ hU).1)
    have h2 := abs_lt.1 h1
    cases ω <;> simp only [Side.sign] <;> constructor <;> linarith [h2.1, h2.2]

/-- **The height on the banks.** -/
theorem inner_val {u u₀ : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) (hu₀ : u₀ ∈ Ioo (-1:ℝ) 1) (hi : (φ u).re ∈ Ioo (-a.width) 0)
    (hm : a.seam = a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ u₀).re) (hne : u ≠ u₀) :
    (a.viewedData (tw ω E.ori)).value (φ u).re = if u₀ < u then -lam a.k + (ω.select (1 - E.integer a) (E.integer a) : ℤ) * period a.k
      else lam a.k - (ω.select (E.integer a) (1 - E.integer a) : ℤ) * period a.k := by
  have e1 := inner_int a.k a.index (tw ω E.ori)
  have e2 := inner_opp a.k a.index (tw ω E.ori)
  rw [sel_tw] at e1
  rw [sel_tw'] at e2
  show (tw ω E.ori).sign * (if _ ∨ _ then _ else arriveHeight a.k a.index (if a.port (tw ω E.ori) + (tw ω E.ori).sign * (φ u).re < a.seam then .left else .right)) = _
  unfold SharedEnd.integer
  rw [← e1, ← e2, hm]
  have hmono : u₀ < u ↔ (φ u₀).re < (φ u).re := (M.sym.mono.lt_iff_lt hu₀ hu).symm
  have hne' : (φ u₀).re ≠ (φ u).re := fun h => hne (M.sym.mono.injOn hu hu₀ h.symm)
  rw [ite_eq_right (by
    unfold Arrival.width at hi
    generalize tw ω E.ori = s
    cases s <;> simp only [port_l, port_r, Side.sign, not_or, not_lt] <;> constructor <;> linarith [hi.1, hi.2])]
  by_cases h1 : u₀ < u
  · rw [ite_eq_left h1]
    have h2 := hmono.1 h1
    generalize tw ω E.ori = s
    cases s
    · rw [ite_eq_left (by simp only [Side.sign]; linarith)]
    · rw [ite_eq_right (by simp only [Side.sign]; linarith)]
  · rw [ite_eq_right h1]
    have h2 := lt_of_le_of_ne (not_lt.1 fun h => h1 (hmono.2 h)) hne'.symm
    generalize tw ω E.ori = s
    cases s
    · rw [ite_eq_right (by simp only [Side.sign]; linarith)]; rfl
    · rw [ite_eq_left (by simp only [Side.sign]; linarith)]; rfl

/-- **The heights agree.** -/
theorem heights (hk : b.k = a.k) (hint : E.integer a = E'.integer b) (hq : ∀ p, a.atSeam p → p = a.seam) {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1)
    (h1 : (φ u).re ∉ (a.viewedData (tw ω E.ori)).changes) (h2 : (h u).re ∉ (b.viewedData (tw ω E'.ori)).changes) :
    (a.viewedData (tw ω E.ori)).value (φ u).re = (b.viewedData (tw ω E'.ori)).value (h u).re := by
  obtain ⟨c, hc, c1, c2⟩ := M.chs.port
  have hc1 : c ∈ Ioo (-1:ℝ) 1 := ⟨hc.1, hc.2.trans one_pos⟩
  have h01 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
  have hio : ∀ {ψ ζ : ℂ → ℂ} {w : ℝ}, Sym ψ ζ → ψ c = (-w:ℝ) → ((ψ u).re ∈ Icc (-w) 0 ↔ u ∈ Icc c 0) := fun {ψ ζ w} S e => by
    have e1 : (ψ c).re = -w := by rw [e, ofReal_re]
    have a1 := S.mono.le_iff_le hc1 hu
    have a2 := S.mono.le_iff_le hu h01
    simp only [e1, S.zero_re] at a1 a2
    exact and_congr a1 a2
  by_cases hi : u ∈ Icc c 0
  · obtain ⟨u₀, hu₀, s1, s2⟩ := M.seam hq
    have hu1 : u₀ ∈ Ioo (-1:ℝ) 1 := ⟨hu₀.1, hu₀.2.trans one_pos⟩
    have hP : ∀ {a : Arrival} {s : Side}, a.port s ∈ a.slitData.changes := fun {a s} => by
      cases s
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hu0 : u ≠ 0 := fun e => not_mem_view h1 (by rw [e, M.sym.zero_re, mul_zero, add_zero]; exact hP)
    have huc : u ≠ c := fun e => not_mem_view h1 (by
      have h3 := M.ends_at c1 (tw ω E.ori).opp
      rw [ite_eq_right (by generalize tw ω E.ori = s; cases s <;> simp [Side.opp])] at h3
      rw [e, ← h3]; exact hP)
    have hne : u ≠ u₀ := fun e => not_mem_view h1 (by
      rw [e, ← s1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hi' : u ∈ Ioo c 0 := ⟨lt_of_le_of_ne hi.1 huc.symm, lt_of_le_of_ne hi.2 hu0⟩
    have hoo : ∀ {ψ ζ : ℂ → ℂ} {w : ℝ}, Sym ψ ζ → ψ c = (-w:ℝ) → (ψ u).re ∈ Ioo (-w) 0 := fun {ψ ζ w} S e => by
      have e1 : (ψ c).re = -w := by rw [e, ofReal_re]
      rw [← e1, ← S.zero_re]
      exact ⟨S.mono hc1 hu hi'.1, S.mono hu h01 hi'.2⟩
    rw [M.inner_val hu hu1 (hoo M.sym c1) s1 hne, M.symm.inner_val hu hu1 (hoo M.sym' c2) s2 hne, hint, hk]
  · obtain ⟨a1, a2, a3⟩ := M.outer_val hu (fun h => hi ((hio M.sym c1).1 h)) h1
    obtain ⟨b1, b2, -⟩ := M.symm.outer_val hu (fun h => hi ((hio M.sym' c2).1 h)) h2
    rw [a1, b1, M.cmp.2.2.2.2.2.2 _ a3 a2 b2]

/-- The room lies in a smaller half-disk of the charts. -/
theorem cover (h2 : ρ < 2) {r : ℝ} (hr : ∀ v ∈ Hc, fs a.stem (tw ω E.ori) (a.port (tw ω E.ori)) v ∈ gw ω G '' hd ρ → ∃ u ∈ hd r, v = φ u) :
    ∀ v ∈ closure half, a.place (tw ω E.ori) v ∈ E.room O → ∃ u ∈ hd r, v = pt (φ u) := by
  intro v hv hin
  obtain ⟨x, ⟨hxO, hx⟩, e⟩ := hin
  obtain ⟨m, hm, rfl⟩ := hx
  have h0 : 0 ≤ m.im := (N27_6Fin.clHalf_sub hm).1
  have h1 := M.rad m hxO h0
  have h3 := place_tw M.win ω ((sg_ball ω).2 (hd_two h2 h1)) (by rwa [sg_im])
  rw [sg_sg, e] at h3
  induction v using OnePoint.rec with
  | infty =>
    exfalso
    have e1 : a.place (tw ω E.ori) pole = pole := by
      show a.stem.hydroChart (translate (a.port (tw ω E.ori)) ((tw ω E.ori).toRight pole)) = pole
      have e2 : (tw ω E.ori).toRight pole = pole := by cases tw ω E.ori <;> rfl
      rw [e2, show translate (a.port (tw ω E.ori)) pole = pole from rfl, M.slit.f_pole]
    exact OnePoint.infty_ne_coe _ (e1.symm.trans h3)
  | coe v =>
    have hv' : v ∈ Hc := N6_3Fin.closure_half_coe hv
    rw [show (OnePoint.some v : Sph) = pt v from rfl, aplace M.slit _ hv'] at h3
    have h4 := sg_inj _ (OnePoint.coe_injective h3)
    obtain ⟨u, hu, e3⟩ := hr v hv' ⟨_, (sg_hd ω).2 h1, h4.symm⟩
    exact ⟨u, hu, congrArg pt e3⟩

/-- **The charts of the step.** -/
theorem slitMatch (hk : b.k = a.k) (h2 : ρ < 2) (hint : E.integer a = E'.integer b) (hq : ∀ p, a.atSeam p → p = a.seam)
    (ha : a.chosen = tw ω E.ori) (hb : b.chosen = tw ω E'.ori) : SlitMatch E E' O a b φ θ h θ' (tu ω t) where
  sym := M.sym
  sym' := M.sym'
  mem := fun _ hu h0 => M.tbase ⟨hu, h0⟩
  cont := (OnePoint.continuous_coe.comp (sg_cont ω)).comp_continuousOn M.chs.cont
  glue := fun _ hu h0 => by rw [ha]; exact M.glue ⟨hu, h0⟩
  glue' := fun _ hu h0 => by rw [hb]; exact M.symm.glue ⟨hu, h0⟩
  cover := by
    obtain ⟨s, hs, h3, h4⟩ := M.chs.cover
    rw [ha, hb]
    exact ⟨s, hs, M.cover h2 h3, M.symm.cover h2 h4⟩
  port := M.chs.port
  field := by
    show coordField (hCap 1) φ _ _ (viewed _ a a.chosen) = coordField (hCap 1) h _ _ (viewed _ b b.chosen)
    rw [ha, hb]
    exact viewed_match M.cmp hk M.slit M.slit' M.win M.win' ω M.chs M.sym M.sym'
  height := fun u hu h3 h4 => by
    rw [ha] at h3 ⊢; rw [hb] at h4 ⊢
    exact M.heights hk hint hq hu h3 h4

end Mch

/-- **Two landed stems which agree give the same integer and common charts of the slits.** -/
theorem matchStep : MatchStep := by
  intro E E' O a b hk hkk _ _ hC ja jb S S' hq be be' he
  obtain ⟨G, w⟩ := exists_win hC.1
  obtain ⟨G', w'⟩ := exists_win hC.2.1
  have mk : ∀ ω, ∃ φ θ h θ' t ρ, ρ < 2 ∧ Mch E E' O a b G G' ω φ θ h θ' t ρ := fun ω => by
    obtain ⟨φ, h, t, ρ, h2, hr, C⟩ := exists_chs hC S S' w w' be.2 be'.2 he ω
    obtain ⟨θ, T⟩ := to_sym C.sym
    obtain ⟨θ', T'⟩ := to_sym C.sym'
    exact ⟨φ, θ, h, θ', t, ρ, h2, hC, S, S', w, w', be.2, be'.2, he, hr, C, T, T'⟩
  have hint : E.integer a = E'.integer b := by
    obtain ⟨φ, θ, h, θ', t, ρ, -, M⟩ := mk .right
    exact integer_eq hk hkk ja jb M.sym M.sym' (viewed_match M.cmp hkk M.slit M.slit' M.win M.win' .right M.chs M.sym M.sym')
  refine ⟨hint, ?_⟩
  obtain ⟨φ, θ, h, θ', t, ρ, h2, M⟩ := mk (if E.integer a ≤ 0 then .right else .left)
  exact ⟨φ, θ, h, θ', _, M.slitMatch hkk h2 hint hq (chosen_eq E a) (by rw [hint]; exact chosen_eq E' b)⟩

end IGBlueprint.Lib.N63_6Fin

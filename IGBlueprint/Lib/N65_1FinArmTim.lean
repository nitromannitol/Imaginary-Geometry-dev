import IGBlueprint.Lib.N64_4FinKno
import IGBlueprint.Lib.N64_4FinLoc
import IGBlueprint.Lib.N63_3FinRpr
import IGBlueprint.Lib.N63_3FinRet

/-!
# Node 65.1, `ArmStep`: the time of the bank and the time of its chords

`exists_theta`: the bank in the cover is the lift of the completed curve, so there is a monotone clock from the time of the completion to the time of the bank.
In this clock the bank runs along the lifts `V a Λ j` of the chords, and a piece of the bank is the image of a piece of a chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam LogLift)
open IGBlueprint.Lib.N64_4Fin (Ang V mm en Lft lift_eq V_proj V_lft V_glue Ed slitChord)
open IGBlueprint.Lib.N63_3Fin (nmap nrun zr ze Rep)
open IGBlueprint.Lib.N64_4Fin (chd)

/-- A piece of a function is a piece of its curve. -/
theorem fun_part {F : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked F φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Curve.ofFun (fun s => F (a + (b - a) * s)) = (Curve.ofFun F).part (φ a) (φ b) := by
  have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hbI : b ∈ Icc (0:ℝ) 1 := ⟨ha.trans hab, hb⟩
  have hin : ∀ s ∈ Icc (0:ℝ) 1, a + (b - a) * s ∈ Icc a b := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hI : ∀ {x}, x ∈ Icc a b → x ∈ Icc (0:ℝ) 1 := fun hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hm : ∀ x ∈ Icc a b, φ x ∈ Icc (φ a) (φ b) := fun x hx => ⟨h.mono haI (hI hx) hx.1, h.mono (hI hx) hbI hx.2⟩
  show _ = Curve.ofFun fun s => (Curve.ofFun F).run (φ a + (φ b - φ a) * s)
  rcases (hm b ⟨hab, le_rfl⟩).1.eq_or_lt with h0 | h0
  · refine N1_2.ofFun_congr fun s hs => ?_
    have h1 := hm _ (hin s hs)
    have h2 : φ (a + (b - a) * s) = φ a := le_antisymm (h1.2.trans h0.symm.le) h1.1
    rw [← h.run _ (hI (hin s hs)), h2, ← h0, sub_self, zero_mul, add_zero]
  · have hd : 0 < φ b - φ a := sub_pos.2 h0
    refine ofFun_reparam (g := fun s => (Curve.ofFun F).run (φ a + (φ b - φ a) * s)) (φ := fun s => (φ (a + (b - a) * s) - φ a) / (φ b - φ a)) ?_ ⟨?_, ?_, ?_⟩ ?_
    · exact (N17_2Window.continuous_run _).comp_continuousOn (by fun_prop)
    · intro s hs t ht hst
      have := h.mono (hI (hin s hs)) (hI (hin t ht)) (by nlinarith : a + (b - a) * s ≤ a + (b - a) * t)
      show _ / _ ≤ _ / _
      gcongr
    · intro s hs
      have h1 := hm _ (hin s hs)
      exact ⟨div_nonneg (by linarith [h1.1]) hd.le, (div_le_one hd).2 (by linarith [h1.2])⟩
    · intro t ht
      have h1 : φ a + (φ b - φ a) * t ∈ Icc (φ a) (φ b) := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      obtain ⟨x, hx, e⟩ := h.surj ⟨(h.maps haI).1.trans h1.1, h1.2.trans (h.maps hbI).2⟩
      rcases hab.eq_or_lt with h2 | h2
      · rw [h2] at h0; exact absurd h0 (lt_irrefl _)
      -- a point of the interval with this value
      obtain ⟨x', hx', e'⟩ : ∃ x' ∈ Icc a b, φ x' = φ a + (φ b - φ a) * t := by
        rcases le_or_gt x a with h3 | h3
        · exact ⟨a, ⟨le_rfl, hab⟩, le_antisymm h1.1 (e ▸ h.mono hx haI h3)⟩
        · rcases le_or_gt b x with h4 | h4
          · exact ⟨b, ⟨hab, le_rfl⟩, le_antisymm (e ▸ h.mono hbI hx h4) h1.2⟩
          · exact ⟨x, ⟨h3.le, h4.le⟩, e⟩
      have hba : 0 < b - a := sub_pos.2 h2
      refine ⟨(x' - a) / (b - a), ⟨div_nonneg (by linarith [hx'.1]) hba.le, (div_le_one hba).2 (by linarith [hx'.2])⟩, ?_⟩
      show (φ (a + (b - a) * ((x' - a) / (b - a))) - φ a) / (φ b - φ a) = t
      rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel, e', add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']
    · intro s hs
      show (Curve.ofFun F).run (φ a + (φ b - φ a) * ((φ (a + (b - a) * s) - φ a) / (φ b - φ a))) = F (a + (b - a) * s)
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, h.run _ (hI (hin s hs))]

variable {K : ℝ} {s e : Side} {a : Arrival} {Z : Curve} {Λ : ℂ → ℂ}

/-- The turn of a copy which is not the last one. -/
def tt (a : Arrival) (j : ℕ) : SphereMap := if j < a.turns then targetMap (-a.width) else id

theorem slt_eq (a : Arrival) (j : ℕ) : slitChord a j = Curve.ofFun fun r => tt a j ((chd a j).run r) := by
  unfold tt
  by_cases hj : j < a.turns
  · rw [show slitChord a j = (chd a j).map (targetMap (-a.width)) from ite_eq_left hj, ite_eq_left hj]; rfl
  · rw [show slitChord a j = chd a j from ite_eq_right hj, ite_eq_right hj]; exact (N63_3Fin.fun_run _).symm

theorem tt_place (a : Arrival) (j : ℕ) (r : ℝ) : nmap a j ((nrun a j).run r) = a.place a.chosen (tt a j ((chd a j).run r)) := by
  rw [show (nrun a j).run r = a.chosen.toRight ((chd a j).run r) from N64_4Fin.run_toRight _ _ _, N63_3Fin.nmap_place, N1_1.toRight_invol]; rfl

/-- The clock from the completion to the bank. -/
structure Theta (a : Arrival) (Z : Curve) (Λ : ℂ → ℂ) (Θ : ℝ → ℝ) (κ : ℕ → ℝ → ℝ) : Prop where
  mono : MonotoneOn Θ (Icc 0 (ze a))
  cont : ContinuousOn Θ (Icc 0 (ze a))
  maps : MapsTo Θ (Icc 0 (ze a)) (Icc 0 1)
  clk : ∀ j, Clk (κ j)
  slt : ∀ j, ∀ r ∈ Icc (0:ℝ) 1, (slitChord a j).run (κ j r) = tt a j ((chd a j).run r)
  run : ∀ j ≤ a.turns, ∀ r ∈ Icc (0:ℝ) 1, Z.run (Θ (j + 1 + r)) = V a Λ j (κ j r)
  proj : ∀ j ≤ a.turns, ∀ r ∈ Icc (0:ℝ) 1, coverOut (-a.z⁻¹) (Z.run (Θ (j + 1 + r))) = nmap a j ((nrun a j).run r)
  pos : ∀ j ≤ a.turns, ∀ r ∈ Icc (0:ℝ) 1, 0 < Θ (j + 1 + r)
  part : ∀ j ≤ a.turns, ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 →
    (Z.part (Θ (j + 1 + p)) (Θ (j + 1 + q))).map (coverOut (-a.z⁻¹)) = ((nrun a j).part p q).map (nmap a j)

theorem tim_mem {j : ℕ} (hj : j ≤ a.turns) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : (j:ℝ) + 1 + r ∈ Icc 0 (ze a) := by
  have h1 : (j:ℝ) ≤ a.turns := by exact_mod_cast hj
  have h2 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  exact ⟨by linarith [hr.1], by unfold ze; linarith [hr.2]⟩

theorem exists_theta (h : N64_4Fin.Known K s e a Z) (A : Ang a Λ) (R : Rep a) : ∃ Θ κ, Theta a Z Λ Θ κ := by
  have hz := h.slit.seed
  have hpos : 0 < ze a := by unfold ze; positivity
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set f1 : ℝ → Sph := fun t => coverOut (-a.z⁻¹) (Z.run t) with hf1
  set f2 : ℝ → Sph := fun x => zr a (ze a * x) with hf2
  have c2 : ContinuousOn f2 (Icc 0 1) := R.cont.comp (by fun_prop) fun x hx => ⟨mul_nonneg hpos.le hx.1, mul_le_of_le_one_right hpos.le hx.2⟩
  obtain ⟨φ, hφ⟩ := exists_clocked (F := f1) h.proj
  obtain ⟨χ, hχ⟩ := exists_clocked c2
  have e12 : Curve.ofFun f1 = Curve.ofFun f2 := by
    refine (show Curve.ofFun f1 = Z.map (coverOut (-a.z⁻¹)) from rfl).trans (h.comp.trans ((N63_6Fin.joined_completed a).trans ((R.joined_zr le_rfl).trans
      (N1_2.ofFun_congr fun x _ => ?_))))
    show zr a _ = zr a _
    congr 2; unfold ze; push_cast; ring
  have L : Lft a.z (Curve.ofFun f1) Z.run := ⟨(N17_2Window.continuous_run Z).continuousOn, h.proj, rfl, fun t ht e' => by
    have := h.arm.simple ⟨ht.1.le, ht.2⟩ h00 (e'.trans h.arm.start.symm)
    exact ht.1.ne' this⟩
  -- the clock of the bank is injective
  have hinj : InjOn φ (Icc 0 1) := by
    have key : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → φ x = φ y → x = y := fun x hx y hy hxy e' =>
      (h.arm.simple hy hx (L.fib hz hφ hx hy hxy e')).symm
    intro x hx y hy e'
    rcases le_total x y with h1 | h1
    · exact key x hx y hy h1 e'
    · exact (key y hy x hx h1 e'.symm).symm
  choose! ι hι hιe using fun t (ht : t ∈ Icc (0:ℝ) 1) => hφ.surj ht
  have hιm : MonotoneOn ι (Icc 0 1) := fun x hx y hy hxy => by
    by_contra hc
    have h1 := hφ.mono (hι y hy) (hι x hx) (not_le.1 hc).le
    rw [hιe x hx, hιe y hy] at h1
    have h2 : x = y := le_antisymm hxy h1
    rw [h2] at hc; exact hc le_rfl
  have hιc : ContinuousOn ι (Icc 0 1) := by
    refine continuousOn_iff_isClosed.2 fun S hS => ⟨φ '' (S ∩ Icc 0 1), ((isCompact_Icc.inter_left hS).image_of_continuousOn (hφ.cont.mono inter_subset_right)).isClosed, ?_⟩
    ext t
    constructor
    · rintro ⟨h1, ht⟩; exact ⟨⟨ι t, ⟨h1, hι t ht⟩, hιe t ht⟩, ht⟩
    · rintro ⟨⟨u, hu, rfl⟩, ht⟩
      refine ⟨?_, ht⟩
      show ι (φ u) ∈ S
      rw [hinj (hι _ ht) hu.2 (hιe _ ht)]; exact hu.1
  set Θ : ℝ → ℝ := fun u => ι (χ (u / ze a)) with hΘ
  have hdiv : ∀ u ∈ Icc 0 (ze a), u / ze a ∈ Icc (0:ℝ) 1 := fun u hu => ⟨div_nonneg hu.1 hpos.le, (div_le_one hpos).2 hu.2⟩
  have hin : ∀ u ∈ Icc 0 (ze a), χ (u / ze a) ∈ Icc (0:ℝ) 1 := fun u hu => hχ.maps (hdiv u hu)
  have hmono : MonotoneOn Θ (Icc 0 (ze a)) := fun x hx y hy hxy => hιm (hin x hx) (hin y hy) (hχ.mono (hdiv x hx) (hdiv y hy) (by gcongr))
  have hcont : ContinuousOn Θ (Icc 0 (ze a)) := hιc.comp (hχ.cont.comp (by fun_prop) hdiv) hin
  have hmaps : MapsTo Θ (Icc 0 (ze a)) (Icc 0 1) := fun u hu => hι _ (hin u hu)
  have hφΘ : ∀ u ∈ Icc 0 (ze a), φ (Θ u) = χ (u / ze a) := fun u hu => hιe _ (hin u hu)
  have hproj : ∀ u ∈ Icc 0 (ze a), coverOut (-a.z⁻¹) (Z.run (Θ u)) = zr a u := fun u hu => by
    have h1 := hφ.run _ (hmaps hu)
    rw [hφΘ u hu, e12, hχ.run _ (hdiv u hu)] at h1
    rw [show coverOut (-a.z⁻¹) (Z.run (Θ u)) = f1 (Θ u) from rfl, ← h1]
    show zr a (ze a * (u / ze a)) = _
    rw [mul_div_cancel₀ _ hpos.ne']
  -- the end
  have hend : Z.run (Θ (ze a)) = pole := by
    have h1 : φ (Θ (ze a)) = φ 1 := by
      rw [hφΘ _ ⟨hpos.le, le_rfl⟩, div_self hpos.ne', hχ.one, hφ.one]
    rw [hinj (hmaps ⟨hpos.le, le_rfl⟩) h01 h1]; exact h.arm.finish
  have hzrj : ∀ j ≤ a.turns, ∀ r ∈ Icc (0:ℝ) 1, zr a (j + 1 + r) = nmap a j ((nrun a j).run r) := fun j hj r hr => by
    rw [R.on_cop hj ⟨by linarith [hr.1], by linarith [hr.2]⟩]; congr 2; ring
  have hz0 : ∀ u ∈ Icc 1 (ze a), Z.run (Θ u) ≠ pt 0 := fun u hu e' => by
    have hu0 : u ∈ Icc 0 (ze a) := ⟨zero_le_one.trans hu.1, hu.2⟩
    have h1u : (1:ℝ) ∈ Icc 0 (ze a) := ⟨zero_le_one, hu.1.trans hu.2⟩
    have h0u : (0:ℝ) ∈ Icc 0 (ze a) := ⟨le_rfl, hpos.le⟩
    have h2 : Θ u = 0 := h.arm.simple (hmaps hu0) h00 (e'.trans h.arm.start.symm)
    have h3 : ∀ x ∈ Icc 0 u, Θ x = 0 := fun x hx => le_antisymm (h2 ▸ hmono ⟨hx.1, hx.2.trans hu.2⟩ hu0 hx.2) (hmaps ⟨hx.1, hx.2.trans hu.2⟩).1
    have h4 := hproj 0 h0u
    have h5 := hproj 1 h1u
    rw [h3 0 ⟨le_rfl, hu0.1⟩] at h4
    rw [h3 1 ⟨zero_le_one, hu.1⟩, h4, R.stem1] at h5
    have h6 : zr a 0 = pt a.z := by unfold zr; rw [ite_eq_left zero_le_one]; exact h.slit.start
    rw [h6] at h5
    have h7 : a.z = (a.x:ℂ) := OnePoint.coe_injective h5
    have h8 : 0 < a.z.im := hz
    rw [h7, Complex.ofReal_im] at h8; exact lt_irrefl _ h8
  -- the clocks of the chords
  have hκ : ∀ j : ℕ, ∃ κ : ℝ → ℝ, Clk κ ∧ ∀ r ∈ Icc (0:ℝ) 1, (slitChord a j).run (κ r) = tt a j ((chd a j).run r) := fun j => by
    have hc : ContinuousOn (fun r => tt a j ((chd a j).run r)) (Icc 0 1) := by
      refine ContinuousOn.comp (g := tt a j) (t := univ) ?_ (N17_2Window.continuous_run _).continuousOn (mapsTo_univ _ _)
      unfold tt
      split_ifs
      · exact (N47_2Fin.turn_target (neg_ne_zero.2 (N62_7Fin.width_pos h.slit).ne')).cont.continuousOn
      · exact continuousOn_id
    obtain ⟨κ, hκ⟩ := exists_clocked hc
    exact ⟨κ, hκ.toClk, fun r hr => by rw [slt_eq]; exact hκ.run r hr⟩
  choose κ hκ1 hκ2 using hκ
  -- the lifts of one chord
  have one : ∀ j ≤ a.turns, Z.run (Θ (j + 1 + 1)) = V a Λ j 1 → ∀ r ∈ Icc (0:ℝ) 1, Z.run (Θ (j + 1 + r)) = V a Λ j (κ j r) := fun j hj h1 => by
    have hm : MapsTo (fun r : ℝ => (j:ℝ) + 1 + r) (Icc 0 1) (Icc 0 (ze a)) := fun r hr => tim_mem hj hr
    refine lift_eq hz (F := fun r => Z.run (Θ (j + 1 + r))) (G := fun r => V a Λ j (κ j r)) isPreconnected_Icc
      ((N17_2Window.continuous_run Z).comp_continuousOn (hcont.comp (by fun_prop) hm)) ((V_lft h A hj).cont.comp (hκ1 j).cont (hκ1 j).maps) ?_
      (fun _ _ => N62_7Fin.up_ne _) (fun r hr => ?_) h01 ?_
    · intro r hr
      exact hz0 _ ⟨by have : (0:ℝ) ≤ j := Nat.cast_nonneg _
                      linarith [hr.1], (hm hr).2⟩
    · show coverOut (-a.z⁻¹) (Z.run (Θ (j + 1 + r))) = coverOut (-a.z⁻¹) (V a Λ j (κ j r))
      rw [hproj _ (hm hr), V_proj h A hj ((hκ1 j).maps hr), hzrj j hj r hr, tt_place, hκ2 j r hr]
    · show _ = V a Λ j (κ j 1)
      rw [(hκ1 j).one]; exact h1
  have key : ∀ i j : ℕ, j + i = a.turns → ∀ r ∈ Icc (0:ℝ) 1, Z.run (Θ (j + 1 + r)) = V a Λ j (κ j r) := by
    intro i
    induction i with
    | zero =>
      intro j hj
      refine one j (by omega) ?_
      have e1 : (j:ℝ) + 1 + 1 = ze a := by unfold ze; rw [← hj]; push_cast; ring
      rw [e1, hend, V_glue h A (by omega : j ≤ a.turns)]
      unfold Ed; rw [ite_eq_right (by omega)]
    | succ i ih =>
      intro j hj
      refine one j (by omega) ?_
      have h1 := ih (j + 1) (by omega) 0 h00
      rw [(hκ1 (j+1)).zero] at h1
      rw [V_glue h A (by omega : j ≤ a.turns)]
      unfold Ed; rw [ite_eq_left (by omega), ← h1]
      congr 2; push_cast; ring
  refine ⟨Θ, κ, hmono, hcont, hmaps, hκ1, hκ2, fun j hj r hr => key (a.turns - j) j (by omega) r hr,
    fun j hj r hr => by rw [hproj _ (tim_mem hj hr), hzrj j hj r hr], fun j hj r hr => ?_, fun j hj p q hp hpq hq => ?_⟩
  · have hm := tim_mem hj hr
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    refine lt_of_le_of_ne (hmaps hm).1 fun e' => hz0 (j + 1 + r) ⟨by linarith [hr.1], hm.2⟩ ?_
    rw [← e']; exact h.arm.start
  have m1 := tim_mem hj ⟨hp, hpq.trans hq⟩
  have m2 := tim_mem hj ⟨hp.trans hpq, hq⟩
  have hle : (j:ℝ) + 1 + p ≤ j + 1 + q := by linarith
  have hT := hmono m1 m2 hle
  have e1 : (Z.part (Θ (j + 1 + p)) (Θ (j + 1 + q))).map (coverOut (-a.z⁻¹)) = Curve.ofFun fun s => f1 (Θ (j + 1 + p) + (Θ (j + 1 + q) - Θ (j + 1 + p)) * s) := by
    refine N62_7Fin.map_ofFun (F := fun s => Z.run (Θ (j + 1 + p) + (Θ (j + 1 + q) - Θ (j + 1 + p)) * s)) ?_ ?_
    · exact (N17_2Window.continuous_run Z).comp_continuousOn (by fun_prop)
    · refine h.proj.comp (by fun_prop) fun s hs => ⟨?_, ?_⟩
      · nlinarith [hs.1, (hmaps m1).1]
      · nlinarith [hs.2, (hmaps m2).2]
  have e2 : ((nrun a j).part p q).map (nmap a j) = Curve.ofFun fun s => f2 ((j + 1 + p) / ze a + ((j + 1 + q) / ze a - (j + 1 + p) / ze a) * s) := by
    refine (N62_7Fin.map_ofFun (F := fun s => (nrun a j).run (p + (q - p) * s)) ?_ ?_).trans (N1_2.ofFun_congr fun s hs => ?_)
    · exact (N17_2Window.continuous_run _).comp_continuousOn (by fun_prop)
    · exact (R.cop_cont hj).comp (f := fun s : ℝ => p + (q - p) * s) (by fun_prop) fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    · show nmap a j ((nrun a j).run (p + (q - p) * s)) = zr a (ze a * _)
      rw [← hzrj j hj _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩]
      congr 1; field_simp; ring
  rw [e1, e2, fun_part hφ (hmaps m1).1 hT (hmaps m2).2, fun_part hχ (hdiv _ m1).1 (by gcongr) (hdiv _ m2).2, hφΘ _ m1, hφΘ _ m2, e12]

end IGBlueprint.Lib.N65_1Fin.ArmS

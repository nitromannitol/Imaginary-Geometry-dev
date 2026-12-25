import IGBlueprint.Lib.PrintedSheetsLight
import IGBlueprint.Lib.PrintedP11SingularDefs
import IGBlueprint.Meetings
import IGBlueprint.Lenses
import IGBlueprint.S29Banks

/-!
# The sheets of two lines are apart, for the passages of the library

`sheets_apart`: the lemma of `PrintedSheetsLight` carried over to `Passage`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedIV

open IGBlueprint

def light (a : Passage) : SheetsLight.Passage := ⟨a.I, a.pos, a.arg, a.offset⟩

theorem light_logPartition {a b c : Passage} (h : logPartition a b c) :
    SheetsLight.logPartition (light a) (light b) (light c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, fun U hU => ?_, fun l hl => ?_, fun l j hl hj he => ?_⟩
  · obtain ⟨h8, l, hl, hd⟩ := h5 U hU
    exact ⟨h8, ⟨l.dom, l.chart, l.turn⟩, hl, hd⟩
  · exact h6 ⟨l.dom, l.chart, l.turn⟩ hl
  · exact h7 ⟨l.dom, l.chart, l.turn⟩ ⟨j.dom, j.chart, j.turn⟩ hl hj he

theorem light_exhauster (U : Window) : SheetsLight.exhauster U = exhauster U := by
  have h : SheetsLight.Exhausts U = Exhausts U := by
    funext V
    rfl
  unfold SheetsLight.exhauster exhauster
  rw [h]

theorem light_endTime (U : Window) (γ : Ray) (n : ℕ) :
    SheetsLight.Ray.endTime U γ n = Ray.endTime U γ n := by
  unfold SheetsLight.Ray.endTime Ray.endTime
  rw [light_exhauster]
  rfl

theorem light_atClock (U : Window) (γ : Ray) (t : ℝ) :
    SheetsLight.Ray.atClock U γ t = Ray.atClock U γ t := by
  unfold SheetsLight.Ray.atClock Ray.atClock
  simp only [light_endTime]

theorem light_logPath (U : Window) (γ : Ray) : SheetsLight.Ray.logPath U γ = Ray.logPath U γ := by
  funext t
  unfold SheetsLight.Ray.logPath Ray.logPath
  rw [light_atClock]
  rfl

theorem light_live (U : Window) (γ : Ray) (t : ℝ) : SheetsLight.Ray.live U γ t = Ray.live U γ t := by
  unfold SheetsLight.Ray.live Ray.live
  simp only [light_endTime]

theorem light_sheets (p : Seed) (θ : ℝ) (γ : Ray) (m : ℤ) :
    light (sheets p θ γ m) = SheetsLight.sheets p θ γ m := by
  have hI : {t | SheetsLight.Ray.live ⊤ γ t} = {t | Ray.live ⊤ γ t} := by
    simp only [light_live]
  have hv : SheetsLight.deck m ∘ SheetsLight.Ray.logPath ⊤ γ = deck m ∘ Ray.logPath ⊤ γ := by
    rw [light_logPath]
    rfl
  unfold light sheets SheetsLight.sheets Passage.logLine SheetsLight.Passage.logLine
  dsimp only
  rw [hI, hv]
  rfl

theorem sheets_apart (p : Seed) (hp : p.good) (hk : p.q < 4) (θ : Fin 2 → ℝ) (γ : Fin 2 → Ray)
    (hθ : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ))
    (h0 : ∀ m, LineFacts (sheets p (θ 0) (γ 0) m))
    (h1 : ∀ m, LineFacts (sheets p (θ 1) (γ 1) m))
    (hlog : logPartition (sheets p (θ 0) (γ 0) 0) (sheets p (θ 1) (γ 1) 0)
      (sheets p (θ 0) (γ 0) 1))
    (harc : ∀ s u : ℝ, s < u →
      ¬ (sheets p (θ 0) (γ 0) 0).pos '' Icc s u ⊆ range (sheets p (θ 0) (γ 0) 1).pos) :
    ∀ m, SheetFacts (sheets p (θ 0) (γ 0) m) (sheets p (θ 1) (γ 1) 0) p.q  := by
  intro m s hs t ht hst
  have e : ∀ (ϑ : ℝ) (g : Ray) (n : ℤ), SheetsLight.sheets p ϑ g n = light (sheets p ϑ g n) :=
    fun ϑ g n => (light_sheets p ϑ g n).symm
  have line : ∀ a : Passage, LineFacts a → SheetsLight.LineFacts (light a) := fun a ha => ha
  have H := SheetsLight.sheets_apart p hp hk θ γ hθ
    (fun n => by rw [e]; exact line _ (h0 n)) (fun n => by rw [e]; exact line _ (h1 n))
    (by rw [e, e, e]; exact light_logPartition hlog)
    (fun u v huv => by rw [e, e]; exact harc u v huv) m
  rw [e, e] at H
  have h := H s hs t ht hst
  refine ⟨fun e he => ?_, fun e d hd => ?_⟩
  · obtain ⟨hpair, f, hf, hsw⟩ := he
    exact h.1 e ⟨hpair, ⟨f.F, f.L⟩, hf, hsw⟩
  · obtain ⟨hpair, f, hf, hfrom, hgap⟩ := hd
    exact h.2 e d ⟨hpair, ⟨f.F, f.L⟩, hf, hfrom, hgap⟩


end IGBlueprint.PrintedIV

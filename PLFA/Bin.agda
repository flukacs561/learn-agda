module PLFA.Bin where

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; sym)
open Eq.≡-Reasoning using (begin_; step-≡-∣; step-≡-⟩; _∎)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _^_)
open import Data.Nat.Properties using (+-comm)

data Bin : Set where
  ⟨⟩ : Bin
  _O : Bin → Bin
  _I : Bin → Bin

_ : Bin
_ = ⟨⟩ I O I I

inc : Bin → Bin
inc ⟨⟩ = ⟨⟩ I
inc (x O) = x I
inc (x I) = (inc x) O

_ : (inc (⟨⟩ I O I I)) ≡ ⟨⟩ I I O O
_ = refl

to : ℕ → Bin
to zero = ⟨⟩
to (suc n) = inc (to n)

from : Bin → ℕ
from ⟨⟩ = 0
from (b O) = from b * 2
from (b I) = from b * 2 + 1

_ : from (⟨⟩ I O I I) ≡ 11
_ = refl

_ : to 11 ≡ ⟨⟩ I O I I
_ = refl

-- Exercise `Bin-predicates`
-- I couldn't solve this, and also couldn't find a solution on the internet.
data One : Bin → Set where
  one : One (⟨⟩ I)
  app-zero : ∀ (b : Bin) → One b → One (b O)
  app-one : ∀ (b : Bin) → One b → One (b I)

data Can : Bin → Set where
  can-zero : Can ⟨⟩
  one-is-can : ∀ (b : Bin) → One b → Can b

one-inc : ∀ (b : Bin) → One b → One (inc b)
one-inc (b O) (app-zero b one-b) = app-one b one-b
one-inc (b I) one = app-zero (inc ⟨⟩) one
one-inc (b I) (app-one b one-b) = app-zero (inc b) (one-inc b one-b)

can-inc' : ∀ (b : Bin) → Can b → Can (inc b)
can-inc' ⟨⟩ can-zero = one-is-can _ one
can-inc' b (one-is-can b one-b) = one-is-can (inc b) (one-inc b one-b)

can-inc : ∀ (b : Bin) → Can b → Can (inc b)
can-inc ⟨⟩ _ = one-is-can (inc ⟨⟩) one
can-inc (b O) (one-is-can (b O) (app-zero b one-b)) = one-is-can (inc (b O)) (app-one b one-b)
can-inc (b I) (one-is-can (⟨⟩ I) one) = one-is-can (inc (b I)) (app-zero (inc b) one)
can-inc (b I) (one-is-can (b I) (app-one b one-b)) = one-is-can (inc (b I)) (app-zero (inc b) (one-inc b one-b))

can-to : ∀ (n : ℕ) → Can (to n)
can-to zero = can-zero
can-to (suc n) = can-inc (to n) (can-to n)

open Eq.≡-Reasoning using (begin_; step-≡-∣; step-≡-⟩; _∎)

-- times-two-adds-O : ∀ (n : ℕ) → to ((suc n) * 2) ≡ (to (suc n)) O
-- times-two-adds-O zero = refl
-- times-two-adds-O (suc n) = begin to ((suc (suc n)) * 2)
--   ≡⟨⟩ to (2 + ((suc n) * 2))
--   ≡⟨⟩ inc (to (1 + ((suc n) * 2)))
--   ≡⟨⟩ inc (inc (to ((suc n) * 2)))
--   ≡⟨ cong (λ x → inc (inc x)) (times-two-adds-O n) ⟩ inc (inc ((to (suc n)) O))
--   ≡⟨⟩ inc ((to (suc n)) I)
--   ≡⟨⟩ (inc (to (suc n))) O
--   ≡⟨⟩ refl

times-two-adds-O : ∀ (n : ℕ) → to ((suc n) * 2) ≡ (to (suc n)) O
times-two-adds-O zero = refl
times-two-adds-O (suc n) = begin to ((suc (suc n)) * 2)
  ≡⟨ cong (λ x → inc (inc x)) (times-two-adds-O n) ⟩ inc (inc ((to (suc n)) O)) ≡⟨⟩ refl

dec : ∀ (b : Bin) → One b → Bin
dec (⟨⟩ I) one = ⟨⟩
dec (b O) (app-zero b one-b) = (dec b one-b) I
dec (b I) (app-one b one-b) = (b O)

postulate inc-dec-is-id : ∀ (b : Bin) → (one-b : One b) → (inc (dec b one-b)) ≡ b
-- inc-dec-is-id : ∀ (b : Bin) → (one-b : One b) → (inc (dec b one-b)) ≡ b
-- inc-dec-is-id (b O) (app-zero b one-b) = begin inc (dec (b O) (app-zero b one-b))
--   ≡⟨⟩ inc ((dec b one-b) I)
--   ≡⟨⟩ (inc (dec b one-b)) O
--   ≡⟨ cong _O (inc-dec-is-id b one-b) ⟩ b O ∎
-- inc-dec-is-id (⟨⟩ I) one = refl
-- inc-dec-is-id (b I) (app-one b one-b) = refl

inc-is-suc : ∀ (b : Bin) → (from (inc b)) ≡ (suc (from b))
inc-is-suc ⟨⟩ = refl
inc-is-suc (b O) = begin from (inc (b O))
  ≡⟨⟩ from (b I)
  ≡⟨⟩ ((from b) * 2) + 1
  ≡⟨ +-comm ((from b) * 2) 1 ⟩ 1 + ((from b) * 2)
  ≡⟨⟩ suc ((from b) * 2)
  ≡⟨⟩ suc (from (b O)) ∎
inc-is-suc (b I) = begin from (inc (b I))
  ≡⟨⟩ from ((inc b) O)
  ≡⟨⟩ (from (inc b)) * 2
  ≡⟨ cong (_* 2) (inc-is-suc b) ⟩ (suc (from b)) * 2
  ≡⟨⟩ 2 + ((from b) * 2)
  ≡⟨⟩ 2 + (from (b O))
  ≡⟨ cong suc (Eq.sym (inc-is-suc (b O))) ⟩ suc (from (b I)) ∎

-- Arra van szükségünk, hogy ha One b, akkor (to b) ≡ suc n 

can-from-id : ∀ (b : Bin) → Can b → to (from b) ≡ b
can-from-id ⟨⟩ can-zero = refl
can-from-id (⟨⟩ I) (one-is-can (⟨⟩ I) one) = refl
can-from-id (b O) (one-is-can (b O) (app-zero b one-b)) = begin to (from (b O))
  ≡⟨⟩ to ((from b) * 2)
  ≡⟨ cong (λ x → to ((from x) * 2)) (Eq.sym (inc-dec-is-id b one-b)) ⟩ to ((from (inc (dec b one-b))) * 2)
  ≡⟨ cong (λ x → to (x * 2)) (inc-is-suc (dec b one-b)) ⟩ to ((suc (from (dec b one-b))) * 2)
  ≡⟨ times-two-adds-O (from (dec b one-b)) ⟩ (to (suc (from (dec b one-b)))) O
  ≡⟨ cong (λ x → (to x) O) (Eq.sym (inc-is-suc (dec b one-b))) ⟩ (to (from (inc (dec b one-b)))) O
  ≡⟨ cong (λ x → (to (from x)) O) (inc-dec-is-id b one-b) ⟩ (to (from b)) O
  ≡⟨ cong _O (can-from-id b (one-is-can b one-b)) ⟩ b O ∎
can-from-id (b I) (one-is-can (b I) (app-one b one-b)) = begin to (from (b I))
  ≡⟨⟩ to (from (inc (b O)))
  ≡⟨ cong to (inc-is-suc (b O)) ⟩ to (suc (from (b O)))
  ≡⟨⟩ inc (to (from (b O)))
  ≡⟨⟩ inc (to ((from b) * 2))
  ≡⟨ cong (λ x → inc (to ((from x) * 2))) (Eq.sym (inc-dec-is-id b one-b)) ⟩ inc (to (((from (inc (dec b one-b)))) * 2))
  ≡⟨ cong (λ x → inc (to (x * 2))) (inc-is-suc (dec b one-b)) ⟩ inc (to (((suc (from (dec b one-b)))) * 2))
  ≡⟨ cong inc (times-two-adds-O (from (dec b one-b))) ⟩ inc ((to (suc (from (dec b one-b)))) O)
  ≡⟨ cong (λ x → inc ((to x) O)) (Eq.sym (inc-is-suc (dec b one-b))) ⟩ inc ((to (from (inc (dec b one-b)))) O)
  ≡⟨ cong (λ x → inc ((to (from x)) O)) (inc-dec-is-id b one-b) ⟩ inc ((to (from b)) O)
  ≡⟨ cong (λ x → inc (x O)) (can-from-id b (one-is-can b one-b)) ⟩ inc (b O) ∎

from∘to : ∀ (n : ℕ) → from (to n) ≡ n
from∘to zero = refl
from∘to (suc n) = begin from (to (suc n))
  ≡⟨⟩ from (inc (to n))
  ≡⟨ inc-is-suc (to n) ⟩ suc (from (to n))
  ≡⟨ cong suc (from∘to n) ⟩ suc n ∎

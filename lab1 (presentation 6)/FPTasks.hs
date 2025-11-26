module FPTasks where

import Data.List (sortBy, nub, intercalate, unfoldr)
import Data.Ord (comparing)
import Data.Maybe (fromMaybe)
import Control.Monad (forM_)
import qualified Data.Map as M

-- ============================================================================
-- РАЗДЕЛ 1: Задачи на свёртку и развёртку списков
-- ============================================================================

-- Развернуть натуральное число n в список всех чисел, меньших его
unfoldNatural :: Integer -> [Integer]
unfoldNatural n = [0 .. n - 1]

-- Развернуть число в список разрядов его двоичного представления
unfoldBinary :: Integer -> [Integer]
unfoldBinary 0 = [0]
unfoldBinary n = reverse (go n)
  where
    go 0 = []
    go x = (x `mod` 2) : go (x `div` 2)

-- Список разрядов преобразовать свёрткой в значение числа
foldBinary :: [Integer] -> Integer
foldBinary = foldl (\acc bit -> acc * 2 + bit) 0

-- Развернуть число в список его простых делителей
primeFactors :: Integer -> [Integer]
primeFactors n = go n 2
  where
    go 1 _ = []
    go x p
      | p * p > x = [x]
      | x `mod` p == 0 = p : go (x `div` p) p
      | otherwise = go x (p + 1)

-- Выразить список первых n чисел Фибоначчи через развёртку
fibonacciList :: Integer -> [Integer]
fibonacciList n = take (fromInteger n) (unfoldr go (0, 1))
  where
    go (a, b) = Just (a, (b, a + b))

-- Бесконечный список чисел Фибоначчи
fibonacciInfinite :: [Integer]
fibonacciInfinite = unfoldr (\(a, b) -> Just (a, (b, a + b))) (0, 1)

-- Развернуть число в сиракузскую последовательность (3n+1)
syracuseSequence :: Integer -> [Integer]
syracuseSequence n = unfoldr go n
  where
    go 1 = Nothing
    go x
      | even x = Just (x, x `div` 2)
      | otherwise = Just (x, 3 * x + 1)

-- Выразить список простых чисел, не превышающих n, через развёртку (решето Эратосфена)
primesUpTo :: Integer -> [Integer]
primesUpTo n
  | n < 2 = []
  | otherwise = sieve [2 .. n]
  where
    sieve [] = []
    sieve (p : xs) = p : sieve [x | x <- xs, x `mod` p /= 0]

-- Бесконечный список всех простых чисел
primesInfinite :: [Integer]
primesInfinite = sieve [2..]
  where
    sieve (p : xs) = p : sieve [x | x <- xs, x `mod` p /= 0]

-- ============================================================================
-- РАЗДЕЛ 2: Двоичное дерево
-- ============================================================================

data BinaryTree a = Empty | Node a (BinaryTree a) (BinaryTree a)
  deriving (Show, Eq)

-- Поэлементное преобразование (map для деревьев)
treeMap :: (a -> b) -> BinaryTree a -> BinaryTree b
treeMap _ Empty = Empty
treeMap f (Node x left right) = Node (f x) (treeMap f left) (treeMap f right)

-- Подсчёт элементов
treeCount :: BinaryTree a -> Int
treeCount Empty = 0
treeCount (Node _ left right) = 1 + treeCount left + treeCount right

-- Обход в глубину (in-order)
treeTraverseD :: (a -> b -> b) -> b -> BinaryTree a -> b
treeTraverseD _ acc Empty = acc
treeTraverseD f acc (Node x left right) =
  let accLeft = treeTraverseD f acc left
      accNode = f x accLeft
      accRight = treeTraverseD f accNode right
  in accRight

-- Обход в ширину (level-order)
treeTraverseW :: (a -> b -> b) -> b -> BinaryTree a -> b
treeTraverseW f acc tree = go [tree] acc
  where
    go [] a = a
    go (Empty : rest) a = go rest a
    go (Node x left right : rest) a =
      go (rest ++ [left, right]) (f x a)

-- Красивый вывод дерева
prettyPrintTree :: Show a => BinaryTree a -> String
prettyPrintTree tree = unlines (go tree 0)
  where
    go Empty _ = []
    go (Node x left right) depth =
      let indent = replicate (depth * 2) ' '
          leftLines = go left (depth + 1)
          rightLines = go right (depth + 1)
      in (indent ++ show x) : leftLines ++ rightLines

-- ============================================================================
-- РАЗДЕЛ 3: Алгебраические выражения
-- ============================================================================

data Expr = Const Double
          | Var String
          | UnaryOp String Expr
          | BinaryOp String Expr Expr
  deriving (Show, Eq)

-- Преобразование выражения в строку
exprToString :: Expr -> String
exprToString (Const x) = show x
exprToString (Var name) = name
exprToString (UnaryOp op expr) = op ++ "(" ++ exprToString expr ++ ")"
exprToString (BinaryOp op left right) =
  "(" ++ exprToString left ++ " " ++ op ++ " " ++ exprToString right ++ ")"

-- Вычисление выражения
evalExpr :: M.Map String Double -> Expr -> Either String Double
evalExpr _ (Const x) = Right x
evalExpr env (Var name) =
  case M.lookup name env of
    Just val -> Right val
    Nothing -> Left $ "Unknown variable: " ++ name
evalExpr env (UnaryOp op expr) = do
  val <- evalExpr env expr
  case op of
    "sin" -> Right (sin val)
    "cos" -> Right (cos val)
    "sqrt" -> if val >= 0 then Right (sqrt val) else Left "sqrt of negative"
    "abs" -> Right (abs val)
    "negate" -> Right (-val)
    _ -> Left $ "Unknown unary operation: " ++ op
evalExpr env (BinaryOp op left right) = do
  lval <- evalExpr env left
  rval <- evalExpr env right
  case op of
    "+" -> Right (lval + rval)
    "-" -> Right (lval - rval)
    "*" -> Right (lval * rval)
    "/" -> if rval /= 0 then Right (lval / rval) else Left "Division by zero"
    "^" -> Right (lval ** rval)
    "max" -> Right (max lval rval)
    "min" -> Right (min lval rval)
    _ -> Left $ "Unknown binary operation: " ++ op

-- Упрощение выражения
simplifyExpr :: Expr -> Expr
simplifyExpr (Const x) = Const x
simplifyExpr (Var name) = Var name
simplifyExpr (UnaryOp op expr) =
  let simplified = simplifyExpr expr
  in case (op, simplified) of
    ("negate", Const x) -> Const (-x)
    _ -> UnaryOp op simplified
simplifyExpr (BinaryOp op left right) =
  let sLeft = simplifyExpr left
      sRight = simplifyExpr right
  in case (op, sLeft, sRight) of
    ("+", Const 0, x) -> x
    ("+", x, Const 0) -> x
    ("+", Const a, Const b) -> Const (a + b)
    ("*", Const 0, _) -> Const 0
    ("*", _, Const 0) -> Const 0
    ("*", Const 1, x) -> x
    ("*", x, Const 1) -> x
    ("*", Const a, Const b) -> Const (a * b)
    ("-", x, Const 0) -> x
    ("-", Const a, Const b) -> Const (a - b)
    _ -> BinaryOp op sLeft sRight

-- Дифференцирование
differentiate :: String -> Expr -> Expr
differentiate _ (Const _) = Const 0
differentiate var (Var name) = if var == name then Const 1 else Const 0
differentiate var (UnaryOp "sin" expr) =
  BinaryOp "*" (UnaryOp "cos" expr) (differentiate var expr)
differentiate var (UnaryOp "cos" expr) =
  BinaryOp "*" (Const (-1)) (BinaryOp "*" (UnaryOp "sin" expr) (differentiate var expr))
differentiate var (UnaryOp "sqrt" expr) =
  BinaryOp "/" (differentiate var expr) (BinaryOp "*" (Const 2) (UnaryOp "sqrt" expr))
differentiate var (UnaryOp op expr) =
  BinaryOp "*" (UnaryOp op expr) (differentiate var expr)
differentiate var (BinaryOp "+" left right) =
  BinaryOp "+" (differentiate var left) (differentiate var right)
differentiate var (BinaryOp "-" left right) =
  BinaryOp "-" (differentiate var left) (differentiate var right)
differentiate var (BinaryOp "*" left right) =
  BinaryOp "+" (BinaryOp "*" (differentiate var left) right)
                (BinaryOp "*" left (differentiate var right))
differentiate var (BinaryOp "/" left right) =
  BinaryOp "/" (BinaryOp "-" (BinaryOp "*" (differentiate var left) right)
                              (BinaryOp "*" left (differentiate var right)))
              (BinaryOp "*" right right)
differentiate var (BinaryOp "^" left right) =
  BinaryOp "*" right (BinaryOp "*" (BinaryOp "^" left (BinaryOp "-" right (Const 1)))
                                    (differentiate var left))
differentiate var (BinaryOp op _ _) = Const 0

-- ============================================================================
-- РАЗДЕЛ 4: Стековая вычислительная машина
-- ============================================================================

data VMCommand = Push Double
               | PushVar String
               | Add | Sub | Mul | Div
               | Neg | Sqrt | Sin | Cos
               | Dup | Pop | Swap
  deriving (Show, Eq)

type Stack = [Double]
type Memory = M.Map String Double

data VMState = VMState { stack :: Stack, memory :: Memory }
  deriving (Show)

type VMResult = Either String VMState

-- Функция для прогона программы
runProgram :: [VMCommand] -> Memory -> Either String Double
runProgram commands mem = do
  VMState s _ <- foldl (\result cmd -> result >>= executeCommand cmd) (Right (VMState [] mem)) commands
  case s of
    [] -> Left "Empty stack"
    (x : _) -> Right x

-- Выполнение одной команды
executeCommand :: VMCommand -> VMState -> VMResult
executeCommand (Push x) (VMState s m) = Right (VMState (x : s) m)
executeCommand (PushVar var) (VMState s m) = do
  val <- case M.lookup var m of
    Just v -> Right v
    Nothing -> Left $ "Unknown variable: " ++ var
  Right (VMState (val : s) m)
executeCommand Add (VMState (b : a : rest) m) = Right (VMState (a + b : rest) m)
executeCommand Add _ = Left "Not enough operands for +"
executeCommand Sub (VMState (b : a : rest) m) = Right (VMState (a - b : rest) m)
executeCommand Sub _ = Left "Not enough operands for -"
executeCommand Mul (VMState (b : a : rest) m) = Right (VMState (a * b : rest) m)
executeCommand Mul _ = Left "Not enough operands for *"
executeCommand Div (VMState (0 : _ : _) m) = Left "Division by zero"
executeCommand Div (VMState (b : a : rest) m) = Right (VMState (a / b : rest) m)
executeCommand Div _ = Left "Not enough operands for /"
executeCommand Neg (VMState (x : rest) m) = Right (VMState (-x : rest) m)
executeCommand Neg _ = Left "Not enough operands for negate"
executeCommand Sqrt (VMState (x : rest) m)
  | x >= 0 = Right (VMState (sqrt x : rest) m)
  | otherwise = Left "sqrt of negative"
executeCommand Sqrt _ = Left "Not enough operands for sqrt"
executeCommand Sin (VMState (x : rest) m) = Right (VMState (sin x : rest) m)
executeCommand Sin _ = Left "Not enough operands for sin"
executeCommand Cos (VMState (x : rest) m) = Right (VMState (cos x : rest) m)
executeCommand Cos _ = Left "Not enough operands for cos"
executeCommand Dup (VMState (x : rest) m) = Right (VMState (x : x : rest) m)
executeCommand Dup _ = Left "Not enough operands for dup"
executeCommand Pop (VMState (_ : rest) m) = Right (VMState rest m)
executeCommand Pop _ = Left "Not enough operands for pop"
executeCommand Swap (VMState (b : a : rest) m) = Right (VMState (a : b : rest) m)
executeCommand Swap _ = Left "Not enough operands for swap"

-- Преобразование выражения в программу ВМ
exprToProgram :: Expr -> [VMCommand]
exprToProgram (Const x) = [Push x]
exprToProgram (Var name) = [PushVar name]
exprToProgram (UnaryOp op expr) =
  exprToProgram expr ++ [opToCommand op]
  where
    opToCommand "sin" = Sin
    opToCommand "cos" = Cos
    opToCommand "sqrt" = Sqrt
    opToCommand "negate" = Neg
    opToCommand _ = error "Unknown unary op"
exprToProgram (BinaryOp op left right) =
  exprToProgram left ++ exprToProgram right ++ [opToCommand op]
  where
    opToCommand "+" = Add
    opToCommand "-" = Sub
    opToCommand "*" = Mul
    opToCommand "/" = Div
    opToCommand _ = error "Unknown binary op"

-- ============================================================================
-- РАЗДЕЛ 5: Дополнительная задача - красивый вывод дерева
-- ============================================================================

data TreeNode = TreeNode { value :: Int, left :: Maybe TreeNode, right :: Maybe TreeNode }
  deriving (Show)

-- Функция для генерации красивого текстового представления дерева
generateTreeDisplay :: TreeNode -> String
generateTreeDisplay root = unlines (drawTree root)
  where
    drawTree node = drawTreeLines (Just node) 0
    
    drawTreeLines Nothing _ = []
    drawTreeLines (Just (TreeNode val l r)) depth =
      let indent = replicate (depth * 4) ' '
          valStr = indent ++ show val
          leftLines = drawTreeLines l (depth + 1)
          rightLines = drawTreeLines r (depth + 1)
      in valStr : (leftLines ++ rightLines)

-- Альтернативный красивый формат с линиями
drawTreePretty :: TreeNode -> [String]
drawTreePretty root = go root "" "" ""
  where
    go (TreeNode val Nothing Nothing) prefix _ _ =
      [prefix ++ show val]
    go (TreeNode val (Just l) Nothing) prefix connPrefix _ =
      (connPrefix ++ show val) : go l (prefix ++ "  ") (prefix ++ "│ ") (prefix ++ "  ")
    go (TreeNode val Nothing (Just r)) prefix _ connPrefix =
      (connPrefix ++ show val) : go r (prefix ++ "  ") (prefix ++ "  ") (prefix ++ "│ ")
    go (TreeNode val (Just l) (Just r)) prefix _ _ =
      (prefix ++ show val)
        : go l (prefix ++ "├─ ") (prefix ++ "│  ") (prefix ++ "   ")
        ++ go r (prefix ++ "└─ ") (prefix ++ "   ") (prefix ++ "   ")

-- ============================================================================
-- ПРИМЕРЫ И ТЕСТЫ
-- ============================================================================

testAll :: IO ()
testAll = do
  putStrLn "=== ТЕСТЫ ЗАДАЧ ФУНКЦИОНАЛЬНОГО ПРОГРАММИРОВАНИЯ ==="
  putStrLn "\n--- Развёртка натуральных чисел ---"
  print (unfoldNatural 5)
  
  putStrLn "\n--- Двоичное представление ---"
  print (unfoldBinary 13)
  print (foldBinary (unfoldBinary 13))
  
  putStrLn "\n--- Простые делители ---"
  print (primeFactors 60)
  
  putStrLn "\n--- Числа Фибоначчи ---"
  print (fibonacciList 10)
  
  putStrLn "\n--- Сиракузская последовательность ---"
  print (take 15 (syracuseSequence 27))
  
  putStrLn "\n--- Простые числа до 30 ---"
  print (primesUpTo 30)
  
  putStrLn "\n--- Двоичное дерево ---"
  let testTree = Node 1 (Node 2 (Node 4 Empty Empty) (Node 5 Empty Empty))
                        (Node 3 (Node 6 Empty Empty) (Node 7 Empty Empty))
  putStrLn (prettyPrintTree testTree)
  putStrLn "Обход в глубину (конкатенация): "
  putStrLn (treeTraverseD (\x acc -> acc ++ show x) "" testTree)
  putStrLn "Обход в ширину (конкатенация): "
  putStrLn (treeTraverseW (\x acc -> acc ++ show x) "" testTree)
  
  putStrLn "\n--- Алгебраические выражения ---"
  let expr = BinaryOp "+" (BinaryOp "*" (Const 4) (Var "x")) (Const 5)
  putStrLn $ "Выражение: " ++ exprToString expr
  putStrLn $ "Значение при x=3: " ++ show (evalExpr (M.fromList [("x", 3)]) expr)
  putStrLn $ "Производная по x: " ++ exprToString (differentiate "x" expr)
  putStrLn $ "Упрощенная производная: " ++ exprToString (simplifyExpr (differentiate "x" expr))
  
  putStrLn "\n--- Стековая машина ---"
  let prog = [Push 5, Push 4, PushVar "x", Mul, Push 2, PushVar "x", PushVar "x", Mul, Mul, Add, Add]
  putStrLn "Программа: 2x^2 + 4x + 5"
  putStrLn $ "Результат при x=3: " ++ show (runProgram prog (M.fromList [("x", 3)]))
  
  putStrLn "\n--- Красивый вывод дерева ---"
  let exampleNode = TreeNode 9 
        (Just (TreeNode 0 
          (Just (TreeNode 4 Nothing Nothing))
          (Just (TreeNode 1 Nothing Nothing))))
        (Just (TreeNode 2
          (Just (TreeNode 0 Nothing Nothing))
          (Just (TreeNode 1 Nothing Nothing))))
  putStrLn "Визуализация дерева:"
  forM_ (drawTreePretty exampleNode) putStrLn
